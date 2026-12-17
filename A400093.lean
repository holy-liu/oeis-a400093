import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Superpolynomial growth of OEIS A400093

The theorem at the end takes the coefficient recurrence (IsSequence) and finite
conditions (Seed) as hypotheses. Seed is checked separately by the two Python
implementations. The infinite deductions below do not use numerical oracles.

* The first section propagates coefficient bounds on sorted products.
* The second instantiates these bounds for the two transforms of the product.
* The third constructs a reserve of weights and counts the remaining choices.
* The last section uses a weighted product bound to prove the conjectured limit.

Source: https://oeis.org/history/view?seq=A400093&v=11
-/

namespace A400093

def hit (t w : ℕ) : ℕ := if t < 2*w ∧ 4*w ≤ 3*t then 1 else 0

def tally (b : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally b t j + hit t (b j)

theorem tally_mono (b : ℕ → ℕ) (t : ℕ) : Monotone (tally b t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [tally]
  omega

/-- Use the last index at or below t/2, even if the sequence has descents. -/
theorem eight (a : ℕ → ℕ) (t L : ℕ) (ht : 4000 < t) (hL : 78 ≤ L)
    (start : a 78 = 1972) (stop : t ≤ a L)
    (ratio : ∀ k, 78 ≤ k → k < L → 20 * a (k+1) ≤ 21 * a k) :
    8 ≤ tally (fun i => a (i+1)) t L := by
  have last : ∃ k, 78 ≤ k ∧ k ≤ L ∧ 2*a k ≤ t ∧
      ∀ i, k < i → i ≤ L → t < 2*a i := by
    have p : ∃ d, d ≤ L - 78 ∧ 2*a (L-d) ≤ t := by
      refine ⟨L-78, le_rfl, ?_⟩
      rw [show L-(L-78) = 78 by omega, start]
      omega
    let d := Nat.find p
    have hd : d ≤ L-78 ∧ 2*a (L-d) ≤ t := Nat.find_spec p
    refine ⟨L-d, by omega, by omega, hd.2, ?_⟩
    intro i hi hiL
    have hn := Nat.find_min p (show L-i < d by omega)
    rw [show L-(L-i) = i by omega] at hn
    omega
  obtain ⟨k, hk, hkL, hsmall, hbig⟩ := last
  have bnd : ∀ j, j ≤ 8 → k+j ≤ L → 4*a (k+j) ≤ 3*t := by
    intro j hj hu
    have step : ∀ r, k+r < L → 20 * a (k+(r+1)) ≤ 21 * a (k+r) :=
      fun r hr => ratio (k+r) (by omega) hr
    have powb : ∀ r, k+r ≤ L → 20^r * a (k+r) ≤ 21^r * a k := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro hr
        have h1 := Nat.mul_le_mul_left (20^r) (step r (by omega))
        have h2 := Nat.mul_le_mul_left 21 (ih (by omega))
        rw [pow_succ, pow_succ]
        nlinarith only [h1, h2]
    have hpow := powb j hu
    have bound : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases bound with h|h|h|h|h|h|h|h|h <;> subst j <;> norm_num at hpow ⊢ <;> omega
  have room : k+8 ≤ L := by
    by_contra hn
    have x := bnd (L-k) (by omega) (by omega)
    rw [show k+(L-k) = L by omega] at x
    omega
  have count : ∀ j, j ≤ 8 → j ≤ tally (fun i => a (i+1)) t (k+j) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have lo := hbig (k+(j+1)) (by omega) (by omega)
      have hi := bnd (j+1) hj (by omega)
      have he : hit t (a (k+j+1)) = 1 := if_pos ⟨lo, hi⟩
      rw [← Nat.add_assoc, tally, he]
      exact Nat.add_le_add_right (ih (by omega)) _
  exact (count 8 le_rfl).trans (tally_mono _ _ room)

/-- For the two arrays use 115 P_j(t) and 21 P_j(t-1) - 20 P_j(t).
The zero-based weight at position i is b i. The prefix length is j. -/
structure Rows (N L : ℕ) (b : ℕ → ℕ) (F : ℕ → ℕ → ℤ) : Prop where
  size : L ≤ N
  rank : ∀ i, i < L → 4000 ≤ i → i < b i
  pos : ∀ i, i < L → 0 < b i
  sorted : Monotone b
  empty : ∀ t, 1 < t → F 0 t = 0
  step : ∀ i, i < L → ∀ t, F (i+1) t =
    F i t + if b i ≤ t then F i (t-b i) else 0
  small : ∀ t, t ≤ 4000 → -230 ≤ F L t
  linear : ∀ t : ℕ, 200 ≤ t → t ≤ 4000 → 230*(t:ℤ) ≤ F L t
  initial : ∀ t, 79 ≤ t → t ≤ 4000 → ∀ j, j ≤ L → 0 ≤ F j t

variable {N L : ℕ} {b : ℕ → ℕ} {F : ℕ → ℕ → ℤ}

theorem stable (h : Rows N L b F) {i t : ℕ} (hi : i ≤ L) (ht : t < b i) :
    F i t = F L t := by
  suffices ∀ j, i ≤ j → j ≤ L → F i t = F j t from this L hi le_rfl
  intro j hji
  induction j, hji using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    intro hj
    have hbt := ht.trans_le (h.sorted ij)
    rw [h.step j (by omega), if_neg (by omega), add_zero]
    exact ih (by omega)

/-- As soon as the sorted prefix has passed 3t/4, it contains every hit. -/
theorem all_hits (h : Rows N L b F) {j t : ℕ} (hj : j ≤ L)
    (done : ∃ i, i < j ∧ 3*t < 4*b i) : tally b t j = tally b t L := by
  obtain ⟨i, hij, hi⟩ := done
  suffices ∀ k, j ≤ k → tally b t j = tally b t k from this L hj
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hb := h.sorted (show i ≤ k by omega)
    have he : hit t (b k) = 0 := if_neg (by omega)
    rw [tally, he, Nat.add_zero, ih]

/-- The same signed induction works for both coefficient arrays. -/
theorem propagate (h : Rows N L b F)
    (supply : ∀ t, 4000 < t → t ≤ N → 8 ≤ tally b t L)
    (t : ℕ) (ht : t ≤ N) :
    (79 ≤ t → ∀ j, j ≤ L → 0 ≤ F j t) ∧
    (200 ≤ t → 230*(t:ℤ) ≤ F L t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases base : t ≤ 4000
    · exact ⟨fun lo => h.initial t lo base, fun lo => h.linear t lo base⟩
    have hfull := supply t (by omega) ht
    have inc : ∀ i, i < L → b i ≤ t → 4*b i ≤ 3*t → 0 ≤ F i (t-b i) := by
      intro i hi le mid
      have hp := h.pos i hi
      exact (ih (t-b i) (by omega) (by omega)).1 (by omega) i (by omega)
    have est : ∀ j, j ≤ L →
        (tally b t j : ℤ) * (230*(t:ℤ)) ≤ 4 * F j t + 920 * (min j t : ℕ) := by
      intro j
      induction j with
      | zero => simp [tally, h.empty t (by omega)]
      | succ i ind =>
        intro hi
        have hp := h.pos i hi
        have pre := ind (by omega)
        rw [tally, h.step i hi, Nat.cast_add, add_mul]
        by_cases hw : b i ≤ t
        · rw [if_pos hw]
          have hilt : i < t := by
            by_contra hne
            have := h.rank i hi (by omega)
            omega
          by_cases yes : t < 2*b i ∧ 4*b i ≤ 3*t
          · rw [show hit t (b i) = 1 from if_pos yes, Nat.cast_one, one_mul]
            have large := (ih (t-b i) (by omega) (by omega)).2 (by omega)
            rw [stable h (show i ≤ L by omega) (show t-b i < b i by omega)]
            omega
          · rw [show hit t (b i) = 0 from if_neg yes, Nat.cast_zero, zero_mul]
            by_cases low : 4*b i ≤ 3*t
            · have := inc i hi hw low
              omega
            · rw [stable h (show i ≤ L by omega) (show t-b i < b i by omega)]
              by_cases sh : t-b i ≤ 4000
              · have := h.small (t-b i) sh
                omega
              · have := (ih (t-b i) (by omega) (by omega)).2 (by omega)
                omega
        · rw [if_neg hw, show hit t (b i) = 0 from if_neg (by omega),
              Nat.cast_zero, zero_mul]
          omega
    have high : ∀ j, j ≤ L → 8 ≤ tally b t j → 230*(t:ℤ) ≤ F j t := by
      intro j hj hh
      have h1 := est j hj
      have h2 := mul_le_mul_of_nonneg_right (show (8:ℤ) ≤ (tally b t j:ℤ) by omega)
        (show (0:ℤ) ≤ 230*(t:ℤ) by omega)
      omega
    refine ⟨?_, fun _ => high L le_rfl hfull⟩
    intro _ j hj
    by_cases done : ∃ i, i < j ∧ 3*t < 4*b i
    · have := high j hj (by rw [all_hits h hj done]; exact hfull)
      omega
    · induction j with
      | zero => rw [h.empty t (by omega)]
      | succ i ind =>
        have low : 4*b i ≤ 3*t := by
          by_contra hn
          exact done ⟨i, Nat.lt_succ_self i, by omega⟩
        have p := ind (by omega) (by
          rintro ⟨k,hk,hh⟩
          exact done ⟨k, by omega, hh⟩)
        rw [h.step i hj, if_pos (by omega)]
        exact add_nonneg p (inc i hj (by omega) low)

end A400093

namespace A400093

abbrev Poly := ℕ → ℤ
def addWeight (p : Poly) (w t : ℕ) := p t + if w ≤ t then p (t-w) else 0

instance : RightCommutative addWeight where
  right_comm p u v := by
    funext t
    unfold addWeight
    split_ifs <;> first | omega | (rw [show t-v-u = t-u-v by omega]; omega)

def coeff (l : List ℕ) : Poly := l.foldl addWeight (fun t => if t = 0 then 1 else 0)
def weights (a : ℕ → ℕ) (L : ℕ) := (List.range L).map fun i => a (i+1)
def cost (signed : Bool) (p : Poly) (t : ℕ) : ℤ :=
  if signed then 21 * (if t = 0 then 0 else p (t-1)) - 20 * p t else 115 * p t

theorem cost_add (s : Bool) (p : Poly) (w : ℕ) :
    cost s (addWeight p w) = addWeight (cost s p) w := by
  funext t
  simp only [cost,addWeight]
  split_ifs <;> first | omega | (rw [show t-1-w = t-w-1 by omega]; omega)

def sortedList (l : List ℕ) := l.mergeSort (fun u v => decide (u ≤ v))

theorem sorted_pair (l : List ℕ) : (sortedList l).Pairwise (· ≤ ·) := by
  have z := List.pairwise_mergeSort (le := fun (u v : ℕ) => decide (u ≤ v))
    (by simp; intros; omega) (by simp; intros; omega) l
  simpa [sortedList] using z

theorem sorted_perm (l : List ℕ) : (sortedList l).Perm l := List.mergeSort_perm _ _

def atIndex (l : List ℕ) (i : ℕ) : ℕ := if hi : i < l.length then l[i] else l.sum

theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp at h ⊢
    rcases h with rfl | hm
    · omega
    · have := ih hm
      omega

theorem mono_at {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) : Monotone (atIndex l) := by
  intro i j ij
  by_cases e : i = j
  · subst j; exact le_rfl
  unfold atIndex
  split_ifs with hi hj hj
  · exact List.pairwise_iff_getElem.mp hs i j hi hj (by omega)
  · exact le_sum_of_mem (List.getElem_mem hi)
  · omega
  · exact le_rfl

def cutoff (K : ℕ) (l : List ℕ) := l.filter fun w => decide (w ≤ K)

theorem cut_coeff (K : ℕ) (l : List ℕ) (t : ℕ) (ht : t ≤ K) :
    coeff (cutoff K l) t = coeff l t := by
  suffices ∀ p : Poly, (cutoff K l).foldl addWeight p t = l.foldl addWeight p t by
    exact this _
  induction l using List.reverseRecOn generalizing t with
  | nil => intro p; rfl
  | append_singleton l w ih =>
    intro p
    by_cases hw : w ≤ K
    · simp [cutoff, List.filter_append, hw, List.foldl_append, addWeight] at *
      rw [ih t ht p, ih (t-w) (by omega) p]
    · simp [cutoff, List.filter_append, hw, List.foldl_append, addWeight,
        show ¬ w ≤ t by omega] at *
      exact ih t ht p

theorem cut_cost (s : Bool) (K : ℕ) (l : List ℕ) (t : ℕ) (ht : t ≤ K) :
    cost s (coeff (cutoff K l)) t = cost s (coeff l) t := by
  unfold cost
  rw [cut_coeff K l t ht, cut_coeff K l (t-1) (by omega)]

theorem cut_weights {a : ℕ → ℕ} {L K : ℕ} (hk : K ≤ L)
    (large : ∀ i, K < i → i ≤ L → i < a i) :
    cutoff K (weights a L) = cutoff K (weights a K) := by
  induction L, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hw := large (n+1) (by omega) le_rfl
    have eq := ih (fun i hi hi' => large i hi (by omega))
    simp [weights,cutoff,List.range_succ,List.filter_append,show ¬ a (n+1) ≤ K by omega] at eq ⊢
    exact eq

theorem weight_len (a : ℕ → ℕ) (L : ℕ) : (weights a L).length = L := by simp [weights]

def good (t w : ℕ) := decide (t < 2*w ∧ 4*w ≤ 3*t)
theorem count_good (f : ℕ → ℕ) (t L : ℕ) :
    ((List.range L).map f).countP (good t) = tally f t L := by
  induction L with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih, tally]
    simp [good, hit]

theorem map_at (l : List ℕ) : (List.range l.length).map (atIndex l) = l := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [atIndex, h']

theorem rank_bound {a : ℕ → ℕ} {l : List ℕ} {L : ℕ}
    (hs : l.Pairwise (· ≤ ·)) (hp : l.Perm (weights a L))
    (large : ∀ i, 8 ≤ i → i ≤ L → i < a i) :
    ∀ i, i < L → 4000 ≤ i → i < atIndex l i := by
  intro i hi hk
  have len := hp.length_eq.trans (weight_len a L)
  by_contra hn
  have he : cutoff i (l.take (i+1)) = l.take (i+1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have jj : j ≤ i := by simp at hj; omega
    have b := mono_at hs jj
    simp only [atIndex, dif_pos (show i < l.length by omega),
      dif_pos (show j < l.length by omega)] at b hn
    simp only [List.getElem_take, decide_eq_true_eq]
    exact le_trans b (by omega)
  have hle : (cutoff i (l.take (i+1))).length ≤ (cutoff i l).length :=
    ((List.take_prefix (i+1) l).filter _).length_le
  have hp' : (cutoff i l).length = (cutoff i (weights a L)).length :=
    (hp.filter _).length_eq
  rw [he, List.length_take, hp', cut_weights (by omega : i ≤ L)
    (fun r hr hrL => large r (by omega) hrL)] at hle
  have hsize : (cutoff i (weights a i)).length ≤ i := by
    exact (List.length_filter_le _ _).trans (weight_len a i).le
  omega

/-- A finite certificate restricted to the active factors in the base range. -/
structure Certificate (a : ℕ → ℕ) : Prop where
  positive : ∀ i, 1 ≤ i → i ≤ 4000 → 0 < a i
  start : a 78 = 1972
  diagonal : ∀ i, 8 ≤ i → i ≤ 4000 → i < a i
  ratio : ∀ i, 78 ≤ i → i < 4000 → 20 * a (i+1) ≤ 21 * a i
  small : ∀ s t, t ≤ 4000 →
    -230 ≤ cost s (coeff (cutoff 4000 (weights a 4000))) t
  linear : ∀ s (t : ℕ), 200 ≤ t → t ≤ 4000 →
    230 * (t:ℤ) ≤ cost s (coeff (cutoff 4000 (weights a 4000))) t
  initial : ∀ s t, 79 ≤ t → t ≤ 4000 → ∀ u : List ℕ,
    List.IsPrefix u (sortedList (cutoff 4000 (weights a 4000))) → 0 ≤ cost s (coeff u) t

def table (s : Bool) (l : List ℕ) (j : ℕ) := cost s (coeff (l.take j))

theorem make_rows {a : ℕ → ℕ} (cert : Certificate a) {l : List ℕ} {L : ℕ}
    (hL : 4000 ≤ L) (hs : l.Pairwise (· ≤ ·)) (hp : l.Perm (weights a L))
    (large : ∀ i, 8 ≤ i → i ≤ L → i < a i)
    (s : Bool) : Rows (L+1) L (atIndex l) (table s l) := by
  have len := hp.length_eq.trans (weight_len a L)
  have eq : cutoff 4000 l = sortedList (cutoff 4000 (weights a 4000)) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      (hs.filter _) (sorted_pair _)
    have hh : (cutoff 4000 l).Perm (cutoff 4000 (weights a L)) := hp.filter _
    rw [cut_weights hL (fun i hi hiL => large i (by omega) hiL)] at hh
    exact hh.trans (sorted_perm _).symm
  have full : ∀ t, t ≤ 4000 →
      table s l L t = cost s (coeff (cutoff 4000 (weights a 4000))) t := by
    intro t ht
    unfold table coeff
    rw [List.take_of_length_le len.le, hp.foldl_eq]
    exact (cut_weights hL (fun i hi hiL => large i (by omega) hiL)) ▸
      (cut_cost s 4000 (weights a L) t ht).symm
  constructor
  · omega
  · exact rank_bound hs hp large
  · intro i hi
    rw [atIndex, dif_pos (show i < l.length by omega)]
    have mem := hp.mem_iff.mp (List.getElem_mem (show i < l.length by omega))
    simp only [weights,List.mem_map,List.mem_range] at mem
    obtain ⟨j,hj,he⟩ := mem
    rw [← he]
    by_cases h : j+1 ≤ 4000
    · exact cert.positive _ (by omega) h
    · have := large (j+1) (by omega) hj
      omega
  · exact mono_at hs
  · intro t ht
    simp [table,cost,coeff,show t ≠ 0 by omega,show t-1 ≠ 0 by omega]
  · intro i hi t
    have hi' : i < l.length := by omega
    unfold table coeff
    rw [List.take_succ_eq_append_getElem hi', List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, cost_add, atIndex, dif_pos hi']
    rfl
  · intro t ht
    rw [full t ht]
    exact cert.small _ _ ht
  · intro t h1 h2
    rw [full t h2]
    exact cert.linear _ _ h1 h2
  · intro t h1 h2 j _
    unfold table
    rw [← cut_cost s 4000 _ t h2]
    apply cert.initial _ _ h1 h2
    rw [← eq]
    exact (List.take_prefix j l).filter _

/-- One-based coefficient definition. No condition is imposed at zero. -/
def IsSequence (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ ∀ L, 3 ≤ L →
    coeff (weights a L) (L+1) = (a (L+1) : ℤ)

theorem at_horizon {a : ℕ → ℕ} (seq : IsSequence a) (cert : Certificate a)
    (L : ℕ) (hL : 4000 ≤ L) (large : ∀ i, 8 ≤ i → i ≤ L → i < a i)
    (rat : ∀ i, 78 ≤ i → i < L → 20 * a (i+1) ≤ 21 * a i) :
    2*(L+1) ≤ a (L+1) ∧ 20 * a (L+1) + 230*(L+1) ≤ 21 * a L := by
  let l := sortedList (weights a L)
  have hs : l.Pairwise (· ≤ ·) := sorted_pair _
  have hp : l.Perm (weights a L) := sorted_perm _
  have len := hp.length_eq.trans (weight_len a L)
  have last := large L (by omega) le_rfl
  have supply : ∀ t, 4000 < t → t ≤ L+1 → 8 ≤ tally (atIndex l) t L := by
    intro t ht hu
    have diff := eight a t L ht (by omega) cert.start (by omega) rat
    rw [← count_good] at diff ⊢
    rw [show (List.range L).map (atIndex l) = l from len ▸ map_at l,
      hp.countP_eq (good t)]
    exact diff
  have both : ∀ s, 230 * ((L+1:ℕ):ℤ) ≤ cost s (coeff (weights a L)) (L+1) := by
    intro s
    have prop := (propagate (make_rows cert hL hs hp large s) supply (L+1) le_rfl).2
      (by omega)
    unfold table coeff at prop
    rw [List.take_of_length_le len.le, hp.foldl_eq] at prop
    exact prop
  have next := seq.2.2.2 L (by omega)
  have prev : coeff (weights a L) L = (a L : ℤ) := by
    obtain ⟨k,rfl⟩ : ∃ k, L = k+1 := ⟨L-1, by omega⟩
    have old := seq.2.2.2 k (by omega)
    have we : weights a (k+1) = weights a k ++ [a (k+1)] := by simp [weights,List.range_succ]
    rw [we]
    unfold coeff at old ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, addWeight, if_neg (by omega)]
    exact (add_zero _).trans old
  have pp := both false
  have dd := both true
  simp only [cost, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero,
    Nat.add_sub_cancel, prev, next] at pp dd
  omega

theorem uniform_bounds {a : ℕ → ℕ} (seq : IsSequence a) (cert : Certificate a) :
    (∀ n, 8 ≤ n → n < a n) ∧
    (∀ k, 78 ≤ k → 20 * a (k+1) ≤ 21 * a k) ∧
    (∀ k, 4000 ≤ k → 2*(k+1) ≤ a (k+1) ∧
       20 * a (k+1) + 230*(k+1) ≤ 21 * a k) := by
  have step : ∀ L, 4000 ≤ L →
      (∀ n, 8 ≤ n → n ≤ L → n < a n) ∧
      (∀ k, 78 ≤ k → k < L → 20 * a (k+1) ≤ 21 * a k) := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => exact ⟨cert.diagonal, cert.ratio⟩
    | succ L hL ih =>
      have bound := at_horizon seq cert L hL ih.1 ih.2
      constructor
      · intro n hn hnl
        by_cases he : n = L+1
        · subst n; omega
        exact ih.1 _ hn (by omega)
      · intro k hk hkl
        by_cases he : k = L
        · subst k; omega
        exact ih.2 _ hk (by omega)
  exact ⟨fun n hn => (step (n+4000) (by omega)).1 n hn (by omega),
    fun k hk => (step (k+4000) (by omega)).2 k hk (by omega),
    fun k hk => at_horizon seq cert k hk (step k hk).1 (step k hk).2⟩

#print axioms uniform_bounds
end A400093

namespace A400093

def Covers (R : List ℕ) := ∀ t, t ≤ R.sum → 1 ≤ coeff R t

structure Seed (a : ℕ → ℕ) : Prop extends Certificate a where
  total : (weights a 78).sum = 37227
  gaps : ∀ i, i < 78 → a (i+1) ≤ (weights a i).sum + 1

variable {a : ℕ → ℕ}

theorem next_weights (a : ℕ → ℕ) (i : ℕ) :
    weights a (i+1) = weights a i ++ [a (i+1)] := by simp [weights,List.range_succ]

theorem next_coeff (l : List ℕ) (w t : ℕ) :
    coeff (l ++ [w]) t = coeff l t + if w ≤ t then coeff l (t-w) else 0 := by
  unfold coeff
  rw [List.foldl_append]
  rfl

theorem nonneg (l : List ℕ) (t : ℕ) : 0 ≤ coeff l t := by
  induction l using List.reverseRecOn generalizing t with
  | nil => simp [coeff]; split <;> omega
  | append_singleton l w ih =>
    rw [next_coeff]
    exact add_nonneg (ih t) (by split; exact ih _; exact le_rfl)

theorem fill {R : List ℕ} (h : Covers R) {w : ℕ} (hw : w ≤ R.sum + 1) :
    Covers (R ++ [w]) := by
  intro t ht
  simp only [List.sum_append, List.sum_singleton] at ht
  rw [next_coeff]
  by_cases lo : t ≤ R.sum
  · exact (h t lo).trans (le_add_of_nonneg_right (by split; exact nonneg _ _; exact le_rfl))
  · rw [if_pos (by omega)]
    exact (h _ (by omega)).trans (le_add_of_nonneg_left (nonneg _ _))

theorem start_reserve (s : Seed a) : Covers (weights a 78) := by
  suffices ∀ i, i ≤ 78 → Covers (weights a i) from this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _ t ht
    simp [weights] at ht
    simp [weights, coeff, ht]
  | succ i ih =>
    intro h
    rw [next_weights]
    exact fill (ih (by omega)) (s.gaps i h)

theorem free_count {R : List ℕ} (hr : Covers R) (f : List ℕ)
    (n : ℕ) (lo : f.sum ≤ n) (hi : n ≤ R.sum) :
    (2 : ℤ)^f.length ≤ coeff (R ++ f) n := by
  induction f using List.reverseRecOn generalizing n with
  | nil => simpa using hr n hi
  | append_singleton f w ih =>
    simp only [List.sum_append, List.sum_singleton] at lo
    rw [← List.append_assoc, next_coeff, if_pos (by omega), List.length_append,
      List.length_singleton, pow_succ]
    have x := ih n (by omega) hi
    have y := ih (n-w) (by omega) (by omega)
    omega

def Ratio (a : ℕ → ℕ) := ∀ i, 78 ≤ i → 20 * a (i+1) ≤ 21 * a i

/-- Select the reserve up to index m. Each selection grows its total by a
factor greater than 3/2, so the square pays for the factor two in the count. -/
theorem reserve (s : Seed a) (r : Ratio a) (m : ℕ) (hm : 78 ≤ m) :
    ∃ f R : List ℕ, (weights a m).Perm (f ++ R) ∧ Covers R ∧ 2*a m ≤ R.sum ∧
      2^R.length ≤ 2^78 * R.sum^2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨[],weights a 78,by simp,start_reserve s,?_,?_⟩
    · rw [s.total, s.start]; decide
    · rw [s.total, weight_len]; decide
  | succ i hi ih =>
    obtain ⟨f,R,perm,cov,half,price⟩ := ih
    have rat := r i hi
    rw [next_weights]
    by_cases sub : 2*a (i+1) ≤ R.sum
    · exact ⟨a (i+1) :: f,R, List.perm_append_comm.trans (perm.cons _),cov,sub,price⟩
    · refine ⟨f,R ++ [a (i+1)],by rw [← List.append_assoc]; exact perm.append_right _,
        fill cov (by omega),?_,?_⟩
      · simp only [List.sum_append,List.sum_singleton]; omega
      · simp only [List.length_append,List.length_singleton,List.sum_append,
          List.sum_singleton,pow_succ _ R.length]
        have sq : R.sum^2 * 2 ≤ (R.sum + a (i+1))^2 := by
          have hsq := Nat.pow_le_pow_left (show 3*R.sum ≤ 2*(R.sum + a (i+1)) by omega) 2
          nlinarith only [hsq, Nat.zero_le (R.sum^2)]
        exact (Nat.mul_le_mul_right 2 price).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ sq)

theorem extend_reserve (r : Ratio a) {m L : ℕ} (hm : 78 ≤ m) (hl : m ≤ L)
    {f R : List ℕ} (p : (weights a m).Perm (f ++ R)) (cov : Covers R)
    (h : 2*a m ≤ R.sum) :
    ∃ T : List ℕ, (weights a L).Perm (f ++ T) ∧ Covers T ∧ 2*a L ≤ T.sum := by
  induction L, hl using Nat.le_induction with
  | base => exact ⟨R,p,cov,h⟩
  | succ i hi ih =>
    obtain ⟨T,perm,c,half⟩ := ih
    have rat := r i (by omega)
    refine ⟨T ++ [a (i+1)],?_,fill c (by omega),?_⟩
    · rw [next_weights,← List.append_assoc]
      exact perm.append_right _
    · simp only [List.sum_append,List.sum_singleton]; omega

/-- Fill the target after arbitrary choices among the free indices. -/
theorem many (seq : IsSequence a) (s : Seed a) {m L : ℕ} (hm : 78 ≤ m)
    (hl : m ≤ L) (budget : (weights a m).sum ≤ L+1) :
    2^m ≤ 2^78 * (L+1)^2 * a (L+1) := by
  have b := uniform_bounds seq s.toCertificate
  obtain ⟨f,R,p,c,h,price⟩ := reserve s b.2.1 m hm
  have size := p.length_eq
  rw [weight_len, List.length_append] at size
  have use := p.sum_eq
  rw [List.sum_append] at use
  obtain ⟨T,pt,ct,ht⟩ := extend_reserve b.2.1 hm hl p c h
  have last := b.1 L (by omega)
  have ways := free_count ct f (L+1) (by omega) (by omega)
  have eq : coeff (T ++ f) = coeff (weights a L) :=
    (pt.trans List.perm_append_comm).symm.foldl_eq _
  rw [eq,seq.2.2.2 L (by omega)] at ways
  have ways' : 2^f.length ≤ a (L+1) := by exact_mod_cast ways
  have cap : R.sum ≤ L+1 := by omega
  rw [size, add_comm, pow_add]
  exact Nat.mul_le_mul (price.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2))) ways'

#print axioms many
end A400093

namespace A400093
open Filter

noncomputable def energy (q : ℝ) (L : ℕ) : ℝ :=
  (min L 8 : ℕ) + (1-q^L)/(1-q)

theorem energy_step {a : ℕ → ℕ} (large : ∀ n, 8 ≤ n → n < a n)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) (i : ℕ) :
    energy q i + q^a (i+1) ≤ energy q (i+1) := by
  have g : (1-q^(i+1))/(1-q) = (1-q^i)/(1-q)+q^i := by
    rw [pow_succ]
    have hn : 1-q ≠ 0 := by linarith
    field_simp
    ring
  unfold energy
  rw [g]
  by_cases hi : i < 8
  · rw [min_eq_left hi.le,min_eq_left hi,Nat.cast_add,Nat.cast_one]
    have le : q^a (i+1) ≤ 1 := pow_le_one₀ hq.le h1.le
    linarith [show 0 ≤ q^i by positivity]
  · rw [min_eq_right (by omega : 8 ≤ i), min_eq_right (by omega : 8 ≤ i+1)]
    have le : q^a (i+1) ≤ q^i :=
      pow_le_pow_of_le_one hq.le h1.le (by have := large (i+1) (by omega); omega)
    linarith

/-- Bound q^t P_L(t) by a constant independent of the horizon L. -/
theorem weighted {a : ℕ → ℕ} (large : ∀ n, 8 ≤ n → n < a n)
    {q : ℝ} (hq : 0 < q) (h1 : q < 1) (L t : ℕ) :
    (coeff (weights a L) t : ℝ) * q^t ≤ Real.exp (energy q L) := by
  induction L generalizing t with
  | zero =>
    by_cases ht : t = 0
    · simp [weights,coeff,ht,energy]
    · simp [weights,coeff,ht,energy]
  | succ i ih =>
    have step := energy_step large hq h1 i
    have up : Real.exp (energy q i) * (q^a (i+1) + 1) ≤ Real.exp (energy q (i+1)) := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr step
    rw [next_weights, next_coeff, Int.cast_add, add_mul]
    rw [mul_add, mul_one, add_comm] at up
    refine (add_le_add (ih t) ?_).trans up
    by_cases hw : a (i+1) ≤ t
    · rw [if_pos hw]
      have ep : q^t = q^(t-a (i+1)) * q^a (i+1) := by rw [← pow_add, Nat.sub_add_cancel hw]
      rw [ep, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih _) (by positivity)
    · rw [if_neg hw, Int.cast_zero, zero_mul]
      positivity

/-- For every real R > 1, partial sums of weights are bounded by C R^m. -/
theorem upper {a : ℕ → ℕ} (seq : IsSequence a) (s : Seed a)
    {R : ℝ} (hr : 1 < R) : ∃ C : ℝ, 0 < C ∧
      ∀ m, ((weights a m).sum : ℝ) ≤ C * R^m := by
  let q := R⁻¹
  have rp : 0 < R := by linarith
  have hp : 0 < q := inv_pos.mpr rp
  have ho : q < 1 := inv_lt_one_of_one_lt₀ hr
  let B := Real.exp (8 + 1/(1-q)) + 3
  have bp : 3 ≤ B := by unfold B; linarith [Real.exp_pos (8 + 1/(1-q))]
  have pt : ∀ j, 1 ≤ j → (a j : ℝ) ≤ B * R^j := by
    intro j hj
    by_cases e : j ≤ 3
    · have ha : a j ≤ 3 := by
        have := seq.1
        have := seq.2.1
        have := seq.2.2.1
        rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with u|u|u <;> subst j <;> omega
      have ha' : (a j:ℝ) ≤ 3 := by exact_mod_cast ha
      exact ha'.trans (bp.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr.le)))
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    have en : energy q i ≤ 8 + 1/(1-q) := by
      unfold energy
      apply add_le_add
      · exact_mod_cast min_le_right i 8
      · exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ q^i by positivity]) (by linarith)
    have v := weighted (uniform_bounds seq s.toCertificate).1 hp ho i (i+1)
    rw [seq.2.2.2 _ (by omega),Int.cast_natCast, show q = R⁻¹ from rfl,
        inv_pow, ← div_eq_mul_inv] at v
    apply (div_le_iff₀ (by positivity : 0 < R^(i+1))).mp
    unfold B
    exact v.trans ((Real.exp_le_exp.mpr en).trans (by linarith))
  let C := B * R / (R - 1)
  have cp : 0 < C := by
    have bpos : 0 < B := by linarith
    have rpos : 0 < R-1 := by linarith
    unfold C
    positivity
  have hC : C * (R-1) = B*R := div_mul_cancel₀ _ (by linarith)
  refine ⟨C,cp,?_⟩
  intro m
  induction m with
  | zero => simpa [weights] using cp.le
  | succ i ih =>
    rw [next_weights,List.sum_append,List.sum_singleton,Nat.cast_add]
    refine (add_le_add ih (pt (i+1) (by omega))).trans (le_of_eq ?_)
    rw [pow_succ]
    linear_combination -R^i * hC

theorem crossing {a : ℕ → ℕ} (seq : IsSequence a) (s : Seed a)
    (n : ℕ) (h : 37227 ≤ n) : ∃ m, 78 ≤ m ∧ m < n ∧
    (weights a m).sum ≤ n ∧ n < (weights a (m+1)).sum := by
  have ex : ∃ k, 78 ≤ k ∧ n < (weights a k).sum := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
    refine ⟨j+1,by omega,?_⟩
    have last := (uniform_bounds seq s.toCertificate).1 (j+1) (by omega)
    rw [next_weights,List.sum_append,List.sum_singleton]
    omega
  let k := Nat.find ex
  have spec : 78 ≤ k ∧ n < (weights a k).sum := Nat.find_spec ex
  have kn : k ≤ n := Nat.find_min' ex (by
    obtain ⟨j,hj⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
    have last := (uniform_bounds seq s.toCertificate).1 (j+1) (by omega)
    rw [hj,next_weights,List.sum_append,List.sum_singleton]
    omega)
  have hk : 78 < k := by
    by_contra hle
    rw [show k = 78 by omega, s.total] at spec
    omega
  have p := Nat.find_min ex (show k-1 < k by omega)
  exact ⟨k-1,by omega,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact spec.2⟩

/-- Take R^(K+3) = 2, then use the last m whose partial sum is at most n. -/
theorem polynomial {a : ℕ → ℕ} (seq : IsSequence a) (s : Seed a) (K : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 37227 ≤ n → (n:ℝ)^(K+1) ≤ A * a n := by
  let J := K+3
  have jp : (0:ℝ) < J := by unfold J; positivity
  let R := Real.exp (Real.log 2 / (J:ℝ))
  have hr : 1 < R := by
    apply Real.one_lt_exp_iff.mpr
    exact div_pos (Real.log_pos (by norm_num)) jp
  have powR : R^J = 2 := by
    unfold R
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ jp.ne', Real.exp_log (by norm_num)]
  obtain ⟨C,hc,hC⟩ := upper seq s hr
  refine ⟨C^J * 2 * 2^78, by positivity, ?_⟩
  intro n hn
  obtain ⟨m,hm,mn,sm,sn⟩ := crossing seq s n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lo : (2:ℝ)^m ≤ 2^78 * (n:ℝ)^2 * a n := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    exact_mod_cast many seq s (L:=j) hm (by omega) sm
  have up : (n:ℝ) ≤ C * R^(m+1) :=
    le_trans (by exact_mod_cast sn.le) (hC (m+1))
  apply le_of_mul_le_mul_left _ (pow_pos hn0 2)
  calc
    (n:ℝ)^2 * (n:ℝ)^(K+1) = (n:ℝ)^J := by rw [← pow_add, show 2+(K+1)=J by unfold J; omega]
    _ ≤ (C * R^(m+1))^J := pow_le_pow_left₀ hn0.le up J
    _ = C^J * 2 * 2^m := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (m+1) J, pow_mul, powR, pow_succ]; ring
    _ ≤ C^J * 2 * (2^78 * (n:ℝ)^2 * a n) :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = _ := by ring

/-- The superpolynomial-growth conjecture. The only external numerical
hypotheses in Seed concern a(1), ..., a(4000). -/
theorem superpolynomial {a : ℕ → ℕ} (seq : IsSequence a) (s : Seed a)
    (d : ℝ) : Tendsto (fun n : ℕ => (a n:ℝ) / (n:ℝ)^d) atTop atTop := by
  obtain ⟨K,hK⟩ := exists_nat_gt d
  obtain ⟨A,ha,hA⟩ := polynomial seq s K
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨M,hm⟩ := exists_nat_gt (A * max b 0)
  filter_upwards [eventually_ge_atTop 37227, eventually_ge_atTop M] with n hn nm
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  have hz : A * max b 0 ≤ n := hm.le.trans (by exact_mod_cast nm)
  have dK : (n:ℝ)^d ≤ (n:ℝ)^K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le n1 hK.le
  refine le_trans (le_max_left b 0) ((le_div_iff₀ (Real.rpow_pos_of_pos np d)).mpr ?_)
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  exact (mul_le_mul hz dK (Real.rpow_pos_of_pos np d).le np.le).trans
    (by rw [← pow_succ']; exact hA n hn)

#check superpolynomial
#print axioms superpolynomial
end A400093
