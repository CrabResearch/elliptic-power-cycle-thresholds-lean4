import Mathlib

/-!
# Elliptic cycle thresholds, §4. Split exterior coordinates

Use the ordered exterior monomials (factor order, then X before Y inside a
factor). A Künneth block fixes the factors D with XY and the factors S with
one letter. In that block a tensor of bidegree (p, |S|-p) is a function on
p-subsets A of S: put X in A and Y elsewhere in S. Thus the diagonal Lie
generators are the unsigned up and down incidence operators. The exterior
sign from commuting entire degree-one factors is separate.

We prove the spanning assertion directly by taking differences on pairs
of slots. All coefficients are over an arbitrary characteristic-zero
splitting field. No complete reducibility or invariant theory is assumed.

* `Diagram.symmetric_copy`, `primitive_span` and `sl2_dim_formula` identify
  the strings and count them. `decomposition` is the direct sum in weight zero.
* `construct_pure` and `span_constructions` give the upper-bound tensors.
* `alternating_pair_duality` and `component_detected_iff` give the extraction
  in §5. `quotient_section` and `symLift_pair` give the normalization in §6.
* `mem_Vle_iff`, `middle_pairing_orthogonality`,
  `middle_pairing_nondegenerate` and `invariant_span_global` are for §7.
-/

noncomputable section
open Finset Module
namespace Proofs.EllipticThresholds.ET_A2

variable {ι K : Type*} [DecidableEq ι] [Field K]
variable {s A B : Finset ι} {i j : ι} {t p : ℕ} {d : Finset ι → K}

/-- The multiplicity of weight 2j. Guard the lower index before natural subtraction. -/
def u (m r j : ℕ) : ℕ :=
  if j ≤ r then m.choose (r+j) * m.choose (r-j) else 0

abbrev Word (s : Finset ι) (p : ℕ) := ↥(s.powersetCard p)
abbrev Tensor (K : Type*) (s : Finset ι) (p : ℕ) := Word s p → K

def restrict (s : Finset ι) (p : ℕ) (d : Finset ι → K) : Tensor K s p :=
  fun A ↦ d A.val

def extend (x : Tensor K s p) (A : Finset ι) : K :=
  if h : A ∈ s.powersetCard p then x ⟨A, h⟩ else 0

@[simp] theorem extend_val (x : Tensor K s p) (A : Word s p) : extend x A.val = x A :=
  by simp [extend]

/-- A coordinate of the alternating tensor X ⊗ Y - Y ⊗ X. -/
def bit (K : Type*) [Field K] (i : ι) (A : Finset ι) : K := if i ∈ A then 1 else 0

def pair (i j : ι) (d : Finset ι → K) (A : Finset ι) : K :=
  (bit K i A - bit K j A) * d A

/-- `Diagram s t d` inserts t disjoint alternating pairs. On the remaining
slots the coefficient 1 on each placement is the unnormalised symmetric lift. -/
inductive Diagram : Finset ι → ℕ → (Finset ι → K) → Prop where
  | sym (s : Finset ι) : Diagram s 0 (fun _ ↦ 1)
  | alt {s : Finset ι} {i j : ι} {t : ℕ} {d : Finset ι → K} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
      (hd : Diagram ((s.erase i).erase j) t d) : Diagram s (t+1) (pair i j d)

def layer (K : Type*) [Field K] (s : Finset ι) (p t : ℕ) : Submodule K (Tensor K s p) :=
  Submodule.span K {x | ∃ d, Diagram s t d ∧ restrict s p d = x}

theorem Diagram.mem (hd : Diagram s t d) (p : ℕ) :
    restrict s p d ∈ layer K s p t :=
  Submodule.subset_span ⟨d, hd, rfl⟩

theorem Diagram.locality (hd : Diagram s t d) (h : ∀ a ∈ s, a ∈ A ↔ a ∈ B) :
    d A = d B := by
  induction hd with
  | sym => rfl
  | @alt s i j t f hi hj _ _ ih =>
    have hf := ih fun a ha ↦ h a (mem_erase.mp (mem_erase.mp ha).2).2
    simp only [pair, bit, hf, h i hi, h j hj]

theorem Diagram.complement (hd : Diagram s t d) (h : s ⊆ B) (A : Finset ι) :
    d (B \ A) = (-1 : K)^t * d A := by
  induction hd with
  | sym => simp
  | @alt s i j t f hi hj _ _ ih =>
    have hf := ih (fun a ha ↦ h (mem_erase.mp (mem_erase.mp ha).2).2)
    simp only [pair, bit, hf, mem_sdiff, h hi, h hj, true_and, pow_succ]
    split_ifs <;> ring

theorem Diagram.bound (hd : Diagram s t d) (ha : A ⊆ s) (hn : d A ≠ 0) :
    t ≤ A.card := by
  induction hd generalizing A with
  | sym => exact Nat.zero_le _
  | @alt s i j t f hi hj hne hf ih =>
    have hv : f A ≠ 0 := right_ne_zero_of_mul hn
    have he : ∀ k, k = i ∨ k = j → k ∈ A → (k = i → j ∉ A) →
        (k = j → i ∉ A) → t+1 ≤ A.card := by
      intro k hk hkA h₁ h₂
      have hs : A.erase k ⊆ (s.erase i).erase j := by
        intro a h
        obtain ⟨hak, haA⟩ := mem_erase.mp h
        simp only [mem_erase, ha haA, and_true]
        rcases hk with rfl | rfl <;> grind
      have hh := ih hs (by
        rw [hf.locality (A := A.erase k) (B := A) (by
          intro a h
          simp only [mem_erase] at h ⊢
          grind)]
        exact hv)
      rw [card_erase_of_mem hkA] at hh
      have := card_pos.mpr ⟨k, hkA⟩
      omega
    by_cases h₁ : i ∈ A <;> by_cases h₂ : j ∈ A
    · simp [pair, bit, h₁, h₂] at hn
    · exact he i (.inl rfl) h₁ (fun _ ↦ h₂) (by grind)
    · exact he j (.inr rfl) h₂ (by grind) (fun _ ↦ h₁)
    · simp [pair, bit, h₁, h₂] at hn

theorem Diagram.bounds (hd : Diagram s t d) (h : restrict s p d ≠ 0) :
    t ≤ p ∧ t + p ≤ s.card := by
  obtain ⟨A, ha⟩ := Function.ne_iff.mp h
  change d A.val ≠ 0 at ha
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp A.property
  have h₁ := hd.bound hs ha
  have h₂ := hd.bound (sdiff_subset (s := s) (t := A.val)) (by
    rw [hd.complement (Subset.refl _)]; exact mul_ne_zero (by simp) ha)
  rw [card_sdiff_of_subset hs] at h₂
  have := card_le_card hs
  omega

/-! ## The two root operators on a diagram -/

private theorem erase_bit (i x : ι) (A : Finset ι) (hx : x ∈ A) :
    bit K i (A.erase x) = bit K i A - (if x = i then 1 else 0) := by
  by_cases h : x = i
  · subst x; simp [bit, hx]
  · simp [bit, Ne.symm h, h]

theorem Diagram.euler (hd : Diagram s t d) (A : Finset ι) :
    ∑ x ∈ A, (d A - d (A.erase x)) = (t : K) * d A := by
  induction hd with
  | sym => simp
  | @alt s i j t f hi hj hne hf ih =>
    have step : ∀ x ∈ A, pair i j f A - pair i j f (A.erase x) =
        (bit K i A - bit K j A) * (f A - f (A.erase x)) +
          ((if x = i then 1 else 0) - (if x = j then 1 else 0)) * f A := by
      intro x hx
      simp only [pair, erase_bit _ x A hx]
      by_cases h : x = i ∨ x = j
      · rw [hf.locality (A := A.erase x) (B := A) (by
          intro a ha
          simp only [mem_erase] at ha ⊢
          grind)]
        ring
      · rw [ite_eq_right (by grind : x ≠ i), ite_eq_right (by grind : x ≠ j)]
        ring
    rw [sum_congr rfl step, sum_add_distrib, ← mul_sum, ih, ← sum_mul,
      sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp only [pair, bit, Nat.cast_succ]
    ring

theorem Diagram.up (hd : Diagram s t d) (A : Finset ι) :
    ∑ x ∈ A, d (A.erase x) = ((A.card : K) - t) * d A := by
  have h := hd.euler A
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linear_combination -h

theorem Diagram.down (hd : Diagram s t d) (A : Finset ι) :
    ∑ x ∈ s \ A, d (insert x A) = (((s \ A).card : K) - t) * d A := by
  have h := hd.up (s \ A)
  rw [hd.complement (Subset.refl s)] at h
  apply mul_left_cancel₀ (show (-1 : K)^t ≠ 0 by simp)
  rw [mul_sum, mul_left_comm _ (((s \ A).card : K) - t), ← h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← hd.complement (Subset.refl s)]
  congr 1
  ext a
  simp only [mem_erase, mem_insert, mem_sdiff]
  tauto

/-! ## Contraction is transposed insertion -/

def contract (i j : ι) (x : Finset ι → K) (A : Finset ι) : K :=
  x (insert i A) - x (insert j A)

private theorem oriented_sum (hi : i ∈ s) (hne : i ≠ j) (p : ℕ) (x : Finset ι → K) :
    (∑ A ∈ s.powersetCard (p+1) with i ∈ A ∧ j ∉ A, x A) =
    ∑ B ∈ ((s.erase i).erase j).powersetCard p, x (insert i B) := by
  refine sum_bij' (fun A _ ↦ A.erase i) (fun B _ ↦ insert i B) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨hA,hiA,hjA⟩ := mem_filter.mp h
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hiA, hc]; omega⟩
    intro a h
    simp only [mem_erase] at h ⊢
    exact ⟨by grind, h.1, ha h.2⟩
  · intro B h
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp h
    have hh : i ∉ B := fun h ↦ (mem_erase.mp (mem_erase.mp (ha h)).2).1 rfl
    have hj : j ∉ B := fun h ↦ (mem_erase.mp (ha h)).1 rfl
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by rw [card_insert_of_notMem hh, hc]⟩,
      mem_insert_self _ _, by simp [Ne.symm hne, hj]⟩
    exact insert_subset hi (fun _ h ↦ (mem_erase.mp (mem_erase.mp (ha h)).2).2)
  · exact fun _ h ↦ insert_erase (mem_filter.mp h).2.1
  · intro B h
    have ha := (mem_powersetCard.mp h).1
    exact erase_insert (fun h ↦ (mem_erase.mp (mem_erase.mp (ha h)).2).1 rfl)
  · intro A h
    rw [insert_erase (mem_filter.mp h).2.1]

/-- After the last contraction, summing the remaining placements is the
coefficient in the ordinary symmetric quotient, before any averaging. -/
theorem alternating_pair_duality (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hd : Diagram ((s.erase i).erase j) t d) (p : ℕ) (x : Finset ι → K) :
    ∑ A ∈ s.powersetCard (p+1), x A * pair i j d A =
    ∑ B ∈ ((s.erase i).erase j).powersetCard p, contract i j x B * d B := by
  have split : ∀ A, x A * pair i j d A =
      (if i ∈ A ∧ j ∉ A then x A * d A else 0) -
      (if j ∈ A ∧ i ∉ A then x A * d A else 0) := by
    intro A
    by_cases h : i ∈ A <;> by_cases k : j ∈ A <;> simp [pair, bit, h, k]
  simp_rw [split]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, oriented_sum hi hne,
    oriented_sum hj hne.symm, show (s.erase j).erase i = (s.erase i).erase j from erase_right_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  have e : ∀ k, k = i ∨ k = j → d (insert k B) = d B := by
    intro k hk
    apply hd.locality
    intro a ha
    simp only [mem_erase, mem_insert] at ha ⊢
    grind
  rw [e i (.inl rfl), e j (.inr rfl), contract, sub_mul]

private theorem exchange_const {A : Finset ι} (x : Finset ι → K)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ B ∈ ((s.erase i).erase j).powersetCard p,
      contract i j x B = 0)
    (hA : A ∈ s.powersetCard (p+1)) (hB : B ∈ s.powersetCard (p+1)) : x A = x B := by
  obtain ⟨ha, ca⟩ := mem_powersetCard.mp hA
  obtain ⟨hb, cb⟩ := mem_powersetCard.mp hB
  by_cases he : A = B
  · rw [he]
  obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (show ¬A ⊆ B from
    fun hs ↦ he (eq_of_subset_of_card_le hs (by omega)))
  obtain ⟨j, hj⟩ := sdiff_nonempty.mpr (show ¬B ⊆ A from
    fun hs ↦ he (eq_of_subset_of_card_le hs (by omega)).symm)
  obtain ⟨hia, hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb, hja⟩ := mem_sdiff.mp hj
  have hne : i ≠ j := by grind
  have hc : (A.erase i).card = p := by rw [card_erase_of_mem hia, ca]; omega
  have hs : A.erase i ⊆ (s.erase i).erase j := by
    intro a h
    simp only [mem_erase] at h ⊢
    exact ⟨by grind, h.1, ha h.2⟩
  have heq := sub_eq_zero.mp (h i (ha hia) j (hb hjb) hne (A.erase i)
    (mem_powersetCard.mpr ⟨hs,hc⟩))
  rw [insert_erase hia] at heq
  have hn : insert j (A.erase i) ∈ s.powersetCard (p+1) := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset (hb hjb) ((erase_subset _ _).trans ha),
      by rw [card_insert_of_notMem (by simp [hja]), hc]⟩
  exact heq.trans (exchange_const x h hn hB)
termination_by (A \ B).card
decreasing_by
  have heq' : insert j (A.erase i) \ B = (A \ B).erase i := by
    ext a
    simp only [mem_sdiff, mem_erase, mem_insert]
    grind
  rw [heq']
  exact card_erase_lt_of_mem hi

variable [CharZero K]

/-- All iterated alternating contractions followed by the symmetric
quotient separate tensors. The proof uses no group invariant theorem. -/
theorem detect_all (x : Finset ι → K)
    (h : ∀ t d, Diagram s t d → ∑ A ∈ s.powersetCard p, x A * d A = 0) :
    ∀ A ∈ s.powersetCard p, x A = 0 := by
  induction p generalizing s x with
  | zero =>
    intro A hA
    have hz := h 0 _ (.sym s)
    simp at hz
    simpa [show A = ∅ from card_eq_zero.mp (mem_powersetCard.mp hA).2] using hz
  | succ p ih =>
    have he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ B ∈ ((s.erase i).erase j).powersetCard p,
        contract i j x B = 0 := by
      intro i hi j hj hne
      apply ih
      intro t d hd
      rw [← alternating_pair_duality hi hj hne hd]
      exact h _ _ (.alt hi hj hne hd)
    intro A hA
    have hz := h 0 _ (.sym s)
    simp only [mul_one] at hz
    rw [sum_congr rfl (fun B hB ↦ exchange_const x he hB hA), sum_const,
      nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨A,hA⟩).ne')

def allDiagrams (K : Type*) [Field K] (s : Finset ι) (p : ℕ) : Set (Tensor K s p) :=
  {x | ∃ t d, Diagram s t d ∧ restrict s p d = x}

theorem diagram_span (s : Finset ι) (p : ℕ) :
    Submodule.span K (allDiagrams K s p) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  let b := Pi.basisFun K (Word s p)
  let x : Tensor K s p := fun A ↦ f (b A)
  have repr (y : Tensor K s p) : f y = ∑ A, x A * y A := by
    conv_lhs => rw [← b.sum_repr y, map_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    simp [b, x, mul_comm]
  have hz : ∀ A ∈ s.powersetCard p, extend x A = 0 := by
    apply detect_all
    intro t d hd
    have h₀ := (Submodule.mem_dualAnnihilator _).mp hf (restrict s p d)
      (Submodule.subset_span ⟨t,d,hd,rfl⟩)
    rw [repr] at h₀
    rw [← sum_coe_sort]
    simpa only [extend_val, restrict] using h₀
  change f = 0
  apply LinearMap.ext
  intro y
  rw [repr]
  exact sum_eq_zero fun A _ ↦ by
    have h₀ := hz _ A.property
    rw [extend_val] at h₀
    rw [h₀, zero_mul]

theorem tensor_induction {P : Tensor K s p → Prop}
    (gen : ∀ t d, Diagram s t d → P (restrict s p d))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) x, P x → P (a • x)) (x : Tensor K s p) : P x := by
  have hx : x ∈ Submodule.span K (allDiagrams K s p) := by rw [diagram_span]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨t,d,hd,rfl⟩ := hz; exact gen t d hd
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

/-! ## Root strings and the primitive spaces -/

omit [CharZero K] in
private theorem ext_add (x y : Tensor K s p) (A : Finset ι) :
    extend (x + y) A = extend x A + extend y A := by
  unfold extend; split <;> simp

omit [CharZero K] in
private theorem ext_smul (c : K) (x : Tensor K s p) (A : Finset ι) :
    extend (c • x) A = c * extend x A := by
  unfold extend; split <;> simp

/-- The diagonal raising operator, changing one Y to X. -/
def E (K : Type*) [Field K] (s : Finset ι) (p : ℕ) : Tensor K s p →ₗ[K] Tensor K s (p+1) where
  toFun x A := ∑ i ∈ A.val, extend x (A.val.erase i)
  map_add' x y := by ext; simp [ext_add, sum_add_distrib]
  map_smul' c x := by ext; simp [ext_smul, mul_sum]

/-- The diagonal lowering operator, changing one X to Y. -/
def F (K : Type*) [Field K] (s : Finset ι) (p : ℕ) : Tensor K s (p+1) →ₗ[K] Tensor K s p where
  toFun y B := ∑ i ∈ s \ B.val, extend y (insert i B.val)
  map_add' x y := by ext; simp [ext_add, sum_add_distrib]
  map_smul' c x := by ext; simp [ext_smul, mul_sum]

omit [CharZero K] in
theorem Diagram.raise (hd : Diagram s t d) (p : ℕ) :
    E K s p (restrict s p d) = ((p : K) + 1 - t) • restrict s (p+1) d := by
  funext A
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp A.property
  change ∑ i ∈ A.val, extend (restrict s p d) (A.val.erase i) = ((p : K) + 1 - t) * d A.val
  have h := hd.up A.val
  rw [hc, Nat.cast_succ] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  have hu : A.val.erase i ∈ s.powersetCard p := mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans ha, by rw [card_erase_of_mem hi, hc]; omega⟩
  simp [extend, hu, restrict]

omit [CharZero K] in
theorem Diagram.lower (hd : Diagram s t d) (p : ℕ) :
    F K s p (restrict s (p+1) d) = ((s.card : K) - p - t) • restrict s p d := by
  funext B
  obtain ⟨hb,hc⟩ := mem_powersetCard.mp B.property
  change ∑ i ∈ s \ B.val, extend (restrict s (p+1) d) (insert i B.val) =
    ((s.card : K) - p - t) * d B.val
  have h := hd.down B.val
  rw [card_sdiff_of_subset hb, Nat.cast_sub (card_le_card hb), hc] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  have hu : insert i B.val ∈ s.powersetCard (p+1) := mem_powersetCard.mpr
    ⟨insert_subset hi hb, by rw [card_insert_of_notMem hn, hc]⟩
  simp [extend, hu, restrict]

/-- The sl₂ commutator in non-bottom weight. -/
theorem sl2_commutator (x : Tensor K s (p+1)) :
    E K s p (F K s p x) - F K s (p+1) (E K s (p+1) x) =
      (2 * ((p : K) + 1) - s.card) • x := by
  induction x using tensor_induction with
  | gen t d hd =>
    rw [hd.lower, map_smul, hd.raise, hd.raise, map_smul, hd.lower, smul_smul,
      smul_smul, ← sub_smul, Nat.cast_succ]
    congr 1
    ring
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, ← hx, ← hy]; abel
  | smul a x hx => rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hx, smul_comm]

omit [CharZero K] in
theorem layer_eigen {x : Tensor K s p} (hx : x ∈ layer K s p t) :
    F K s p (E K s p x) = (((p : K) + 1 - t) * ((s.card : K) - p - t)) • x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨d, hd, rfl⟩ := h
    rw [hd.raise, map_smul, hd.lower, smul_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

omit [CharZero K] in
private theorem lift_mem {M : Type*} [AddCommGroup M] [Module K M] (L : Submodule K M)
    (x : M) (c : K) (hc : c ≠ 0) (h : c • x ∈ L) : x ∈ L := by
  simpa [hc] using L.smul_mem c⁻¹ h

theorem EF_surjective (hp : s.card ≤ 2*p+1) :
    Function.Surjective ((E K s p).comp (F K s p)) := by
  let T := (E K s p).comp (F K s p)
  intro x
  change x ∈ LinearMap.range T
  induction x using tensor_induction with
  | gen t d hd =>
    by_cases hz : restrict s (p+1) d = 0
    · rw [hz]; exact Submodule.zero_mem _
    obtain ⟨_,ht⟩ := hd.bounds hz
    have h₁ : (s.card : K) - p - t ≠ 0 := by
      intro he
      apply (show (s.card : K) ≠ (t : K)+p by
        exact_mod_cast (show s.card ≠ t+p by omega))
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)
    have h₂ : (p : K) + 1 - t ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (show p+1 ≠ t by omega)
    apply lift_mem _ _ _ (mul_ne_zero h₁ h₂)
    exact ⟨restrict s (p+1) d, by
      dsimp [T]; rw [hd.lower, map_smul, hd.raise, smul_smul]⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | smul c x hx => exact Submodule.smul_mem _ c hx

/-- At the top of a string there are only alternating pairs and X's.
Exactly these diagrams span the primitive kernel. -/
theorem primitive_span (hp : s.card ≤ 2*p) (ht : t + p = s.card) :
    layer K s p t = LinearMap.ker (E K s p) := by
  have hle : layer K s p t ≤ LinearMap.ker (E K s p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, hd, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hd.raise]
    have hz : restrict s (p+1) d = 0 := by
      by_contra h
      have := (hd.bounds h).2
      omega
    rw [hz, smul_zero]
  refine le_antisymm hle ?_
  intro x hx
  have hs : x ∈ LinearMap.range (F K s p) ⊔ layer K s p t := by
    clear hx
    induction x using tensor_induction with
    | gen k d hd =>
      by_cases hz : restrict s p d = 0
      · rw [hz]; exact Submodule.zero_mem _
      by_cases hk : k = t
      · subst k; exact Submodule.mem_sup_right (hd.mem p)
      have h₁ : (s.card : K) - p - k ≠ 0 := by
        have := (hd.bounds hz).2
        intro he
        apply (show (s.card : K) ≠ (k : K)+p by exact_mod_cast (show s.card ≠ k+p by omega))
        exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)
      apply Submodule.mem_sup_left
      apply lift_mem _ _ _ h₁
      exact ⟨_, hd.lower p⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | smul c x hx => exact Submodule.smul_mem _ c hx
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hs
  have hy : y = 0 := by
    apply LinearMap.injective_iff_surjective.mpr (EF_surjective (K := K) (s := s) (p := p) (by omega))
    rw [map_zero, LinearMap.comp_apply]
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp (hle hz), add_zero] at hx
    exact hx
  rwa [hy, map_zero, zero_add]

theorem layer_step (h₁ : t ≤ p) (h₂ : t+p < s.card) :
    finrank K (layer K s p t) = finrank K (layer K s (p+1) t) := by
  have hu : layer K s (p+1) t ≤ (layer K s p t).map (E K s p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    apply lift_mem _ _ ((p : K)+1-t) (by
      rw [sub_ne_zero]; exact_mod_cast (show p+1 ≠ t by omega))
    exact ⟨_,hd.mem p, hd.raise p⟩
  have hv : layer K s p t ≤ (layer K s (p+1) t).map (F K s p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,hd,rfl⟩
    apply lift_mem _ _ ((s.card : K)-p-t) (by
      intro he
      apply (show (s.card : K) ≠ (t : K)+p by exact_mod_cast (show s.card ≠ t+p by omega))
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he))
    exact ⟨_, hd.mem (p+1), hd.lower p⟩
  exact le_antisymm ((Submodule.finrank_mono hv).trans (Submodule.finrank_map_le _ _))
    ((Submodule.finrank_mono hu).trans (Submodule.finrank_map_le _ _))

variable {b : ℕ}

/-- Weight zero in the Sym^(2j) string of the block with 2b odd slots. -/
def Vblock (K : Type*) [Field K] (s : Finset ι) (b j : ℕ) : Submodule K (Tensor K s b) :=
  if j ≤ b then layer K s b (b-j) else ⊥

theorem block_dimension (hs : s.card = 2*b) (j : ℕ) :
    finrank K (Vblock K s b j) + s.card.choose (b+j+1) = s.card.choose (b+j) := by
  by_cases hj : j ≤ b
  · have shift (k : ℕ) (hk : k ≤ j) :
        finrank K (layer K s b (b-j)) = finrank K (layer K s (b+k) (b-j)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (ih (by omega)).trans (layer_step (by omega) (by omega))
    rw [Vblock, ite_eq_left hj, shift j le_rfl, primitive_span (by omega) (by omega)]
    have he : Function.Surjective (E K s (b+j)) := by
      intro y
      obtain ⟨x,hx⟩ := EF_surjective (K := K) (s := s) (p := b+j) (by omega) y
      exact ⟨_,hx⟩
    have h := (E K s (b+j)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr he, finrank_top] at h
    rw [add_comm]
    simpa [Tensor, Word, finrank_pi, card_powersetCard] using h
  · rw [Vblock, ite_eq_right hj, Submodule.finrank_eq_zero.mpr rfl,
      Nat.choose_eq_zero_of_lt (show s.card < b+j+1 by omega),
      Nat.choose_eq_zero_of_lt (show s.card < b+j by omega)]

/-! ## Middle pairing -/

omit [CharZero K] in
private theorem edge_sum (s : Finset ι) (p : ℕ) (x y : Finset ι → K) :
    (∑ A ∈ s.powersetCard (p+1), ∑ i ∈ A, x (A.erase i) * y A) =
    ∑ B ∈ s.powersetCard p, ∑ i ∈ s \ B, x B * y (insert i B) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.1.erase a.2, a.2⟩) (fun a _ ↦ ⟨insert a.2 a.1, a.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ h
    obtain ⟨hA,hi⟩ := mem_sigma.mp h
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset i A).trans ha,
      by change (A.erase i).card = p; rw [card_erase_of_mem hi, hc]; omega⟩,
      mem_sdiff.mpr ⟨ha hi, notMem_erase _ _⟩⟩
  · rintro ⟨B,i⟩ h
    obtain ⟨hB,hi⟩ := mem_sigma.mp h
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
    obtain ⟨his,hin⟩ := mem_sdiff.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset his hb,
      by change (insert i B).card = p+1; rw [card_insert_of_notMem hin, hc]⟩, mem_insert_self _ _⟩
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]

omit [CharZero K] in
theorem root_adjoint (x : Tensor K s p) (y : Tensor K s (p+1)) :
    ∑ A, E K s p x A * y A = ∑ B, x B * F K s p y B := by
  have h := edge_sum s p (extend x) (extend y)
  rw [← sum_coe_sort, ← sum_coe_sort (s.powersetCard p)] at h
  simp only [extend_val, ← sum_mul, ← mul_sum] at h
  exact h

omit [CharZero K] in
theorem casimir_adjoint (x y : Tensor K s p) :
    ∑ A, F K s p (E K s p x) A * y A = ∑ A, x A * F K s p (E K s p y) A := by
  rw [← root_adjoint]
  exact (sum_congr rfl (fun _ _ ↦ mul_comm _ _)).trans
    ((root_adjoint y (E K s p x)).symm.trans (sum_congr rfl (fun _ _ ↦ mul_comm _ _)))

omit [CharZero K] in
theorem block_eigen (hs : s.card = 2*b) {j : ℕ} {x : Tensor K s b} (hx : x ∈ Vblock K s b j) :
    F K s b (E K s b x) = ((j : K) * (j+1)) • x := by
  unfold Vblock at hx
  split at hx
  next hj =>
    rw [layer_eigen hx, hs, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  next =>
    change x = 0 at hx
    rw [hx, map_zero, map_zero, smul_zero]

theorem dot_orthogonal (hs : s.card = 2*b) {j k : ℕ} (hne : j ≠ k)
    {x y : Tensor K s b} (hx : x ∈ Vblock K s b j) (hy : y ∈ Vblock K s b k) :
    ∑ A, x A * y A = 0 := by
  have hh := casimir_adjoint x y
  rw [block_eigen hs hx, block_eigen hs hy] at hh
  have h₀ : (j : K) * (j+1) ≠ (k : K) * (k+1) := by
    exact_mod_cast (show j * (j+1) ≠ k * (k+1) by
      rcases lt_or_gt_of_ne hne with h|h <;> nlinarith)
  apply (mul_eq_zero.mp (show ((j : K)*(j+1) - k*(k+1)) * ∑ A, x A * y A = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr h₀)
  rw [sub_mul, sub_eq_zero, mul_sum, mul_sum]
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hh

def opposite (hs : s.card = 2*b) (A : Word s b) : Word s b :=
  ⟨s \ A.val, mem_powersetCard.mpr ⟨sdiff_subset, by
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp A.property
    rw [card_sdiff_of_subset ha, hc, hs]; omega⟩⟩

@[simp] theorem opposite_twice (hs : s.card = 2*b) (A : Word s b) :
    opposite hs (opposite hs A) = A :=
  Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp A.property).1)

omit [CharZero K] in
theorem opposite_sign (hs : s.card = 2*b) {j : ℕ} {x : Tensor K s b} (hx : x ∈ Vblock K s b j)
    (A : Word s b) : x (opposite hs A) = (-1 : K)^(b-j) * x A := by
  unfold Vblock at hx
  split at hx
  · induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨d,hd,rfl⟩ := h
      exact hd.complement (Subset.refl _) _
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy, mul_add]
    | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, hx, mul_left_comm]
  · change x = 0 at hx
    simp [hx]

/-- The product of the alternating forms up to the common Künneth sign.
In the ordered exterior basis the two signs cancel in weight zero. -/
def blockPair (hs : s.card = 2*b) (x y : Tensor K s b) : K :=
  ∑ A, x A * y (opposite hs A)

theorem block_orthogonal (hs : s.card = 2*b) {j k : ℕ} (hne : j ≠ k)
    {x y : Tensor K s b} (hx : x ∈ Vblock K s b j) (hy : y ∈ Vblock K s b k) :
    blockPair hs x y = 0 := by
  unfold blockPair
  simp_rw [opposite_sign hs hy, mul_left_comm (x _) ((-1 : K)^(b-k))]
  rw [← mul_sum, dot_orthogonal hs hne hx hy, mul_zero]

/-- Coefficient after contracting the indicated pairs and passing to Sym.
The one-step recursion is `alternating_pair_duality`. -/
def coefficient (x : Tensor K s p) (d : Finset ι → K) : K := ∑ A, x A * d A.val

omit [CharZero K] in
theorem coefficient_eq (x : Tensor K s p) (d : Finset ι → K) :
    coefficient x d = ∑ A ∈ s.powersetCard p, extend x A * d A := by
  rw [← sum_coe_sort]
  simp only [extend_val, coefficient]

theorem detects_layer (hs : s.card = 2*b) {j : ℕ} {x : Tensor K s b}
    (hx : x ∈ Vblock K s b j) (hn : x ≠ 0) :
    j ≤ b ∧ ∃ d, Diagram s (b-j) d ∧ coefficient x d ≠ 0 := by
  have hj : j ≤ b := by
    by_contra h
    rw [Vblock, ite_eq_right h] at hx
    exact hn hx
  refine ⟨hj, ?_⟩
  by_contra! h
  have he : ∀ A ∈ s.powersetCard b, extend x A = 0 := by
    apply detect_all
    intro t d hd
    rw [← coefficient_eq]
    by_cases hz : restrict s b d = 0
    · change ∑ A, x A * restrict s b d A = 0
      simp [hz]
    have ht := (hd.bounds hz).1
    by_cases heq : j = b-t
    · exact h d (by rwa [show b-j = t by omega])
    have hy : restrict s b d ∈ Vblock K s b (b-t) := by
      rw [Vblock, ite_eq_left (by omega : b-t ≤ b), show b-(b-t) = t by omega]
      exact hd.mem _
    exact dot_orthogonal hs heq hx hy
  apply hn
  funext A
  simpa only [extend_val, Pi.zero_apply] using he _ A.property

/-- The rational section of the weight-zero symmetric quotient. -/
def symLift (K : Type*) [Field K] (s : Finset ι) (b : ℕ) (z : K) : Tensor K s b :=
  fun _ ↦ z / (s.card.choose b : K)

omit [DecidableEq ι] in
theorem quotient_section (hs : s.card = 2*b) (z : K) :
    coefficient (symLift K s b z) (fun _ ↦ 1) = z := by
  have hn : (s.card.choose b : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (by omega : b ≤ s.card)).ne'
  simp [coefficient, symLift, Word, card_powersetCard, nsmul_eq_mul, hn, mul_div_cancel₀]

/-! ## The entire exterior degree, including the one-dimensional factors -/

variable {m r : ℕ}

/-- S is the set of degree-one factors and D the set of degree-two factors.
The remaining factors have degree zero. -/
abbrev Block (m r : ℕ) :=
  {z : Finset (Fin m) × Finset (Fin m) // Disjoint z.1 z.2 ∧ z.1.card + 2*z.2.card = 2*r}

namespace Block

def odd (B : Block m r) := B.val.1
def pts (B : Block m r) := B.val.2
def half (B : Block m r) := B.odd.card / 2

theorem disj (B : Block m r) : Disjoint B.odd B.pts := B.property.1

theorem size (B : Block m r) : B.odd.card = 2*B.half := by
  have h : B.odd.card + 2*B.pts.card = 2*r := B.property.2
  unfold half
  omega

theorem degree (B : Block m r) : B.half + B.pts.card = r := by
  have h : B.odd.card + 2*B.pts.card = 2*r := B.property.2
  have := B.size
  omega

theorem ext {B C : Block m r} (h₁ : B.odd = C.odd) (h₂ : B.pts = C.pts) : B = C :=
  Subtype.ext (Prod.ext h₁ h₂)

end Block

abbrev WeightWord (m r j : ℕ) := Σ B : Block m r, Word B.odd (B.half+j)
abbrev Monomial (m r j : ℕ) :=
  Word (univ : Finset (Fin m)) (r+j) × Word (univ : Finset (Fin m)) (r-j)

/-- Collect the X sites and Y sites separately, counting each double site in both. -/
def collect {j : ℕ} (w : WeightWord m r j) : Monomial m r j :=
  let B := w.1
  let A := w.2.val
  have ha : A ⊆ B.odd := (mem_powersetCard.mp w.2.property).1
  have hc : A.card = B.half+j := (mem_powersetCard.mp w.2.property).2
  have hd := B.degree
  have hs := B.size
  (⟨A ∪ B.pts, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_union_of_disjoint (B.disj.mono_left ha)]; omega⟩⟩,
   ⟨(B.odd \ A) ∪ B.pts, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_union_of_disjoint (B.disj.mono_left sdiff_subset), card_sdiff_of_subset ha]
    have := card_le_card ha
    omega⟩⟩)

private theorem collect_recover {j : ℕ} (w : WeightWord m r j) :
    let X := (collect w).1.val
    let Y := (collect w).2.val
    X ∩ Y = w.1.pts ∧ (X \ Y) ∪ (Y \ X) = w.1.odd ∧ X \ Y = w.2.val := by
  have hs := (mem_powersetCard.mp w.2.property).1
  have hd := disjoint_left.mp w.1.disj
  dsimp only [collect]
  refine ⟨?_, ?_, ?_⟩ <;> ext a <;>
    simp only [mem_union, mem_sdiff, mem_inter] <;>
    have := @hd a <;> have := @hs a <;> tauto

theorem collect_injective (m r j : ℕ) :
    Function.Injective (collect (m := m) (r := r) (j := j)) := by
  rintro ⟨B,A⟩ ⟨C,D⟩ he
  have hu := collect_recover (j := j) (m := m) (r := r) ⟨B,A⟩
  have hv := collect_recover (j := j) (m := m) (r := r) ⟨C,D⟩
  rw [he] at hu
  have h : B = C := Block.ext (hu.2.1.symm.trans hv.2.1) (hu.1.symm.trans hv.1)
  subst C
  have h' : A = D := Subtype.ext (hu.2.2.symm.trans hv.2.2)
  rw [h']

theorem collect_surjective {j : ℕ} (hj : j ≤ r) :
    Function.Surjective (collect (m := m) (r := r) (j := j)) := by
  rintro ⟨⟨X,hX⟩,⟨Y,hY⟩⟩
  have hx := (mem_powersetCard.mp hX).2
  have hy := (mem_powersetCard.mp hY).2
  have ha := card_sdiff_add_card_inter X Y
  have hb := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hb
  have hd : Disjoint (X \ Y) (Y \ X) := by
    simp only [disjoint_left, mem_sdiff]
    tauto
  have hs : Disjoint ((X \ Y) ∪ (Y \ X)) (X ∩ Y) := by
    simp only [disjoint_left, mem_union, mem_sdiff, mem_inter]
    tauto
  let B : Block m r := ⟨⟨(X \ Y) ∪ (Y \ X), X ∩ Y⟩, hs, by
    dsimp only
    rw [card_union_of_disjoint hd]
    omega⟩
  have ht : (X \ Y).card = B.half + j := by
    have h := B.degree
    change B.half + (X ∩ Y).card = r at h
    omega
  let A : Word B.odd (B.half+j) := ⟨X \ Y, mem_powersetCard.mpr ⟨subset_union_left, ht⟩⟩
  refine ⟨⟨B,A⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change X \ Y ∪ (X ∩ Y) = X
    ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  · change (((X \ Y) ∪ (Y \ X)) \ (X \ Y)) ∪ (X ∩ Y) = Y
    ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto

theorem weight_count (m r j : ℕ) :
    ∑ B : Block m r, B.odd.card.choose (B.half+j) = u m r j := by
  unfold u
  split
  next hj =>
    have h := Fintype.card_congr (Equiv.ofBijective _ ⟨collect_injective m r j,
      collect_surjective hj⟩)
    simpa only [WeightWord, Monomial, Word, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] using h
  next hj =>
    apply sum_eq_zero
    intro B _
    have := B.degree
    have := B.size
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- The weight-zero exterior space, in ordered Künneth coordinates. -/
abbrev ExteriorZero (K : Type*) (m r : ℕ) :=
  (B : Block m r) → Tensor K B.odd B.half

/-- Independent weight-zero vectors in each isotypic block. -/
abbrev V (K : Type*) [Field K] (m r j : ℕ) :=
  (B : Block m r) → ↥(Vblock K B.odd B.half j)

theorem sl2_dim_add (K : Type*) [Field K] [CharZero K] (m r j : ℕ) :
    finrank K (V K m r j) + u m r (j+1) = u m r j := by
  unfold V
  rw [← weight_count, ← weight_count, finrank_pi_fintype, ← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  rw [← Nat.add_assoc]
  exact block_dimension B.size j

/-- Section 4. Subtraction of neighbouring weight multiplicities, without
an assumed decomposition or a dimension hypothesis. -/
theorem sl2_dim_formula (K : Type*) [Field K] [CharZero K] (m r j : ℕ) :
    finrank K (V K m r j) = u m r j - u m r (j+1) := by
  have := sl2_dim_add K m r j
  omega

/-- In middle degree the double slots pair with the empty slots. -/
def Block.dual (B : Block m r) (hm : m = 2*r) : Block m r :=
  ⟨(B.odd, univ \ (B.odd ∪ B.pts)), by
    constructor
    · simp only [disjoint_left, mem_sdiff, mem_union]
      tauto
    · dsimp only
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_union_of_disjoint B.disj]
      have := B.size
      have := B.degree
      omega⟩

theorem Block.dual_dual (B : Block m r) (hm : m = 2*r) : (B.dual hm).dual hm = B := by
  refine Block.ext ?_ ?_
  · rfl
  change univ \ (B.odd ∪ (univ \ (B.odd ∪ B.pts))) = B.pts
  ext i
  have h : i ∈ B.odd → i ∉ B.pts := fun hi ↦ disjoint_left.mp B.disj hi
  simp only [mem_sdiff, mem_union, mem_univ]
  tauto

def middlePair (hm : m = 2*r) (x y : ExteriorZero K m r) : K :=
  ∑ B, blockPair B.size (x B) (y (B.dual hm))

def vector {j : ℕ} (x : V K m r j) : ExteriorZero K m r := fun B ↦ (x B).val

/-- Orthogonality for the middle exterior pairing, with complementary
Künneth blocks and complementary placements within each block. -/
theorem middle_pairing_orthogonality (hm : m = 2*r) {j k : ℕ} (hne : j ≠ k)
    (x : V K m r j) (y : V K m r k) : middlePair hm (vector x) (vector y) = 0 := by
  apply sum_eq_zero
  intro B _
  exact block_orthogonal B.size hne (x B).property (y (B.dual hm)).property

/-- Successive cumulative dimensions, including every layer up to j. -/
def through (K : Type*) [Field K] (m r j : ℕ) : ℕ :=
  ∑ k ∈ range (j+1), finrank K (V K m r k)

theorem through_eq (K : Type*) [Field K] [CharZero K] (m r j : ℕ) :
    through K m r j = u m r 0 - u m r (j+1) := by
  have aux (n : ℕ) : (∑ k ∈ range n, finrank K (V K m r k)) + u m r n = u m r 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_assoc, sl2_dim_add, ih]
  unfold through
  have := aux (j+1)
  omega

theorem dimension_table (K : Type*) [Field K] [CharZero K] :
    (through K 2 1 0, through K 2 1 1) = (3,4) ∧
    (through K 3 1 0, through K 3 1 1) = (6,9) ∧
    (through K 3 2 0, through K 3 2 1) = (6,9) ∧
    (through K 4 2 0, through K 4 2 1, through K 4 2 2) = (20,35,36) ∧
    (through K 6 3 0, through K 6 3 1, through K 6 3 2, through K 6 3 3) =
      (175,364,399,400) := by
  simp only [through_eq]
  decide

theorem E4_layers (K : Type*) [Field K] [CharZero K] :
    (finrank K (V K 4 2 0), finrank K (V K 4 2 1), finrank K (V K 4 2 2)) =
      (20,15,1) := by
  simp only [sl2_dim_formula]
  decide

/-! ## The group action and the invariant subspace

The row of the tensor action of a 2 × 2 matrix is a product of standard
matrix entries. This lets us check the invariant interpretation of the
primitive kernel against SL₂ itself, including over non-algebraically
closed fields. -/

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

def entry (g : Mat K) (A B : Finset ι) (i : ι) : K :=
  g (if i ∈ A then 0 else 1) (if i ∈ B then 0 else 1)

def row (g : Mat K) (s A B : Finset ι) : K := ∏ i ∈ s, entry g A B i

def transform (g : Mat K) (s : Finset ι) (p : ℕ) (d : Finset ι → K) (A : Finset ι) : K :=
  ∑ B ∈ s.powersetCard p, row g s A B * d B

def Fixed (x : Tensor K s p) : Prop :=
  ∀ g : Mat K, g.det = 1 → ∀ A ⊆ s, transform g s p (extend x) A = extend x A

omit [CharZero K] in
theorem row_contract (g : Mat K) (hg : g.det = 1) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (hB : B ⊆ (s.erase i).erase j) (A : Finset ι) :
    contract i j (row g s A) B = (bit K i A - bit K j A) * row g ((s.erase i).erase j) A B := by
  have h₁ : i ∉ B := fun h ↦ (mem_erase.mp (mem_erase.mp (hB h)).2).1 rfl
  have h₂ : j ∉ B := fun h ↦ (mem_erase.mp (hB h)).1 rfl
  have expand (k : ι) (hk : k = i ∨ k = j) :
      row g s A (insert k B) = entry g A (insert k B) i *
        (entry g A (insert k B) j * row g ((s.erase i).erase j) A B) := by
    unfold row
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,hj⟩ : j ∈ s.erase i)]
    congr 1
    congr 1
    apply prod_congr rfl
    intro a ha
    have hn : a ≠ k := by simp only [mem_erase] at ha; grind
    simp [entry, hn]
  rw [contract, expand i (.inl rfl), expand j (.inr rfl)]
  rw [Matrix.det_fin_two] at hg
  by_cases ha : i ∈ A <;> by_cases hb : j ∈ A <;>
    simp [entry, bit, ha, hb, h₁, h₂, hne, hne.symm] <;>
    first | ring1 | linear_combination (row g ((s.erase i).erase j) A B) * hg |
      linear_combination -(row g ((s.erase i).erase j) A B) * hg

omit [CharZero K] in
theorem transform_pair (g : Mat K) (hg : g.det = 1) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (hd : Diagram ((s.erase i).erase j) t d) (p : ℕ) (A : Finset ι) :
    transform g s (p+1) (pair i j d) A = (bit K i A - bit K j A) *
      transform g ((s.erase i).erase j) p d A := by
  unfold transform
  rw [alternating_pair_duality hi hj hne hd, mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [row_contract g hg hi hj hne (mem_powersetCard.mp hB).1, mul_assoc]

omit [CharZero K] in
theorem Diagram.fixed_all (hd : Diagram s t d) (hs : s.card = 2*t)
    (g : Mat K) (hg : g.det = 1) (A : Finset ι) :
    transform g s t d A = d A := by
  induction hd with
  | sym =>
    simp only [Nat.mul_zero, card_eq_zero] at hs
    subst hs
    simp [transform, row]
  | @alt s i j t f hi hj hne hf ih =>
    have hc : ((s.erase i).erase j).card = 2*t := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩), card_erase_of_mem hi]
      omega
    rw [transform_pair g hg hi hj hne hf, ih hc]
    rfl

omit [CharZero K] in
theorem Diagram.fixed (hd : Diagram s t d) (hs : s.card = 2*t) :
    Fixed (restrict s t d) := by
  intro g hg A hA
  have he : transform g s t (extend (restrict s t d)) A = transform g s t d A := by
    apply sum_congr rfl
    intro B hB
    simp [extend, restrict, hB]
  rw [he, hd.fixed_all hs g hg]
  by_cases h : A ∈ s.powersetCard t
  · simp [extend, h, restrict]
  · simp only [extend, h, ↓reduceDIte]
    by_contra hn
    have h₁ := hd.bound hA hn
    have h₂ := hd.bound (sdiff_subset (s := s) (t := A)) (by
      rw [hd.complement (Subset.refl _)]; exact mul_ne_zero (by simp) hn)
    rw [card_sdiff_of_subset hA] at h₂
    have := card_le_card hA
    exact h (mem_powersetCard.mpr ⟨hA, by omega⟩)

omit [CharZero K] in
theorem layer_fixed (hs : s.card = 2*b) {x : Tensor K s b} (hx : x ∈ layer K s b b) :
    Fixed x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨d,hd,rfl⟩ := h
    exact hd.fixed hs
  | zero =>
    intro g _ A _
    have h : ∀ B, extend (0 : Tensor K s b) B = 0 := by intro B; unfold extend; split <;> rfl
    simp [transform, h]
  | add x y _ _ hx hy =>
    intro g hg A hA
    simp only [ext_add, transform, mul_add, sum_add_distrib]
    exact congrArg₂ (· + ·) (hx g hg A hA) (hy g hg A hA)
  | smul c x _ hx =>
    intro g hg A hA
    simp only [ext_smul, transform, mul_left_comm (row g s A _) c, ← mul_sum]
    exact congrArg (c * ·) (hx g hg A hA)

def shear (K : Type*) [Field K] : Mat K := !![1,1;0,1]

omit [CharZero K] in
theorem shear_row (hB : B ⊆ s) (A : Finset ι) :
    row (shear K) s A B = if B ⊆ A then 1 else 0 := by
  unfold row
  split
  next he =>
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ B
    · simp [entry, shear, hi, he hi]
    · by_cases ha : i ∈ A <;> simp [entry, shear, hi, ha]
  next he =>
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr he
    obtain ⟨hib, hia⟩ := mem_sdiff.mp hi
    exact prod_eq_zero (hB hib) (by simp [entry, shear, hib, hia])

omit [CharZero K] in
theorem shear_next (x : Tensor K s p) (A : Word s (p+1)) :
    transform (shear K) s p (extend x) A.val = E K s p x A := by
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp A.property
  have h₀ : transform (shear K) s p (extend x) A.val =
      ∑ B ∈ s.powersetCard p with B ⊆ A.val, extend x B := by
    unfold transform
    rw [sum_filter]
    apply sum_congr rfl
    intro B hB
    rw [shear_row (mem_powersetCard.mp hB).1]
    split <;> simp
  rw [h₀]
  symm
  change ∑ i ∈ A.val, extend x (A.val.erase i) = _
  refine sum_bij (fun i _ ↦ A.val.erase i) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ha, by
      rw [card_erase_of_mem hi, hc]; omega⟩, erase_subset _ _⟩
  · intro i hi k _ he
    by_contra h
    have hn : i ∈ A.val.erase k := mem_erase.mpr ⟨h,hi⟩
    rw [← he] at hn
    exact notMem_erase _ _ hn
  · intro B hB
    obtain ⟨hb,hh⟩ := mem_filter.mp hB
    have cb := (mem_powersetCard.mp hb).2
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬A.val ⊆ B from fun h ↦ by
      have := card_le_card h
      omega)
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    refine ⟨i,hia, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro a h
      exact mem_erase.mpr ⟨by grind, hh h⟩
    · rw [card_erase_of_mem hia, hc, cb]
      omega

omit [CharZero K] in
theorem Fixed.primitive {x : Tensor K s p} (hx : Fixed x) : E K s p x = 0 := by
  funext A
  have ha := (mem_powersetCard.mp A.property).1
  have hc := (mem_powersetCard.mp A.property).2
  have hn : A.val ∉ s.powersetCard p := by simp [hc]
  rw [← shear_next, hx (shear K) (by simp [shear, Matrix.det_fin_two]) _ ha]
  simp [extend, hn]

/-- In weight zero, SL₂-invariants are exactly the span of products of
alternating pairs, as used for the characteristic-zero classes in §7. -/
theorem invariant_span (hs : s.card = 2*b) (x : Tensor K s b) :
    Fixed x ↔ x ∈ layer K s b b := by
  refine ⟨fun hx ↦ ?_, layer_fixed hs⟩
  rw [primitive_span (by omega) (by omega), LinearMap.mem_ker]
  exact hx.primitive

theorem invariant_iff_Vzero (x : ExteriorZero K m r) :
    (∀ B, Fixed (x B)) ↔ ∃ y : V K m r 0, vector y = x := by
  constructor
  · intro h
    exact ⟨fun B ↦ ⟨x B, by simpa [Vblock] using (invariant_span B.size _).mp (h B)⟩, rfl⟩
  · rintro ⟨y,rfl⟩ B
    apply (invariant_span B.size _).mpr
    simpa [Vblock, vector] using (y B).property

/-- In particular the invariant part on the fourth power has rank twenty. -/
theorem E4_invariant_dimension (K : Type*) [Field K] [CharZero K] :
    finrank K (V K 4 2 0) = 20 := by
  rw [sl2_dim_formula]
  decide

/-- One Künneth summand and one test diagram detect any nonzero layer. -/
theorem alternating_pair_detection {j : ℕ} (x : V K m r j) (hn : x ≠ 0) :
    ∃ B : Block m r, j ≤ B.half ∧ ∃ d, Diagram B.odd (B.half-j) d ∧
      coefficient (vector x B) d ≠ 0 := by
  obtain ⟨B,hB⟩ := Function.ne_iff.mp hn
  exact ⟨B,detects_layer B.size (x B).property (fun h ↦ hB (Subtype.ext h))⟩

/-- A pair diagram for another layer has zero coefficient, even if that
other layer lies above the one being constructed. -/
theorem other_contractions_zero (hs : s.card = 2*b) {j k : ℕ} (hk : k ≤ b)
    (hne : j ≠ k) {x : Tensor K s b} (hx : x ∈ Vblock K s b j)
    (hd : Diagram s (b-k) d) : coefficient x d = 0 := by
  have hy : restrict s b d ∈ Vblock K s b k := by
    rw [Vblock, ite_eq_left hk]
    exact hd.mem b
  exact dot_orthogonal hs hne hx hy

/-! ## Decomposition, cumulative spaces and extraction -/

abbrev Pieces (K : Type*) [Field K] (m r n : ℕ) :=
  (j : Fin n) → V K m r j.val

/-- Sum any initial segment of the layers inside the ambient exterior space. -/
def assemble (K : Type*) [Field K] (m r n : ℕ) : Pieces K m r n →ₗ[K] ExteriorZero K m r where
  toFun x := ∑ j, vector (x j)
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intros; rfl
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply sum_congr rfl
    intros; rfl

variable {n : ℕ}

/-- On a sum of layers, a t-pair contraction followed by the symmetric
quotient sees only the j-component with j = b - t. -/
theorem coefficient_assemble (x : Pieces K m r n) (j : Fin n) (B : Block m r)
    (hj : j.val ≤ B.half) {d : Finset (Fin m) → K} (hd : Diagram B.odd (B.half-j.val) d) :
    coefficient (assemble K m r n x B) d = coefficient (vector (x j) B) d := by
  change coefficient ((∑ i, vector (x i)) B) d = _
  simp only [coefficient, Finset.sum_apply, sum_mul]
  rw [sum_comm]
  refine sum_eq_single j (fun k _ hne ↦ ?_) (by simp)
  exact other_contractions_zero B.size hj (fun h ↦ hne (Fin.ext h)) (x k B).property hd

theorem assemble_injective (K : Type*) [Field K] [CharZero K] (m r n : ℕ) :
    Function.Injective (assemble K m r n) := by
  intro x y h
  have hz : assemble K m r n (x-y) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  funext j
  by_contra hn
  obtain ⟨B,hj,d,hd,hc⟩ := alternating_pair_detection ((x-y) j) hn
  apply hc
  rw [← coefficient_assemble (x-y) j B hj hd, hz]
  simp [coefficient]

theorem pieces_rank (K : Type*) [Field K] (m r n : ℕ) :
    finrank K (Pieces K m r n) = ∑ j ∈ range n, finrank K (V K m r j) := by
  unfold Pieces
  rw [finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]

/-- The actual cumulative subspace in §2. -/
def Vle (K : Type*) [Field K] (m r j : ℕ) := LinearMap.range (assemble K m r (j+1))

theorem cumulative_dimension (K : Type*) [Field K] [CharZero K] (m r j : ℕ) :
    finrank K (Vle K m r j) = u m r 0 - u m r (j+1) := by
  rw [Vle, LinearMap.finrank_range_of_inj (assemble_injective K m r (j+1)), pieces_rank]
  exact through_eq K m r j

theorem exterior_rank (K : Type*) [Field K] (m r : ℕ) :
    finrank K (ExteriorZero K m r) = u m r 0 := by
  unfold ExteriorZero
  rw [finrank_pi_fintype, ← weight_count]
  apply sum_congr rfl
  intro B _
  simp only [Tensor, Word, finrank_pi, Fintype.card_coe, card_powersetCard, Nat.add_zero]

theorem assemble_surjective (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    Function.Surjective (assemble K m r (r+1)) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [exterior_rank]
  change finrank K (Vle K m r r) = _
  rw [cumulative_dimension, show u m r (r+1) = 0 by simp [u], Nat.sub_zero]

/-- The unique weight-zero decomposition into symmetric-power types. -/
def decomposition (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    Pieces K m r (r+1) ≃ₗ[K] ExteriorZero K m r :=
  LinearEquiv.ofBijective _ ⟨assemble_injective K m r _, assemble_surjective K m r⟩

theorem component_detected_iff (x : ExteriorZero K m r) (j : Fin (r+1)) :
    (decomposition K m r).symm x j ≠ 0 ↔
      ∃ B : Block m r, j.val ≤ B.half ∧ ∃ d, Diagram B.odd (B.half-j.val) d ∧
        coefficient (x B) d ≠ 0 := by
  let z := (decomposition K m r).symm x
  have he : assemble K m r (r+1) z = x := (decomposition K m r).apply_symm_apply x
  constructor
  · intro hn
    obtain ⟨B,hj,d,hd,hc⟩ := alternating_pair_detection (z j) hn
    exact ⟨B,hj,d,hd, by rw [← he, coefficient_assemble z j B hj hd]; exact hc⟩
  · rintro ⟨B,hj,d,hd,hc⟩ hz
    change z j = 0 at hz
    rw [← he, coefficient_assemble z j B hj hd, hz] at hc
    simp [coefficient, vector] at hc

theorem pure_component {j : ℕ} (x : V K m r j) (k : Fin (r+1)) (hne : j ≠ k.val) :
    (decomposition K m r).symm (vector x) k = 0 := by
  by_contra hn
  obtain ⟨B,hk,d,hd,hc⟩ := (component_detected_iff (vector x) k).mp hn
  exact hc (other_contractions_zero B.size hk hne (x B).property hd)

/-- The middle form has no radical on any one layer. The detecting
diagram is placed in the block complementary to the detected summand. -/
theorem middle_pairing_nondegenerate (hm : m = 2*r) {j : ℕ} (x : V K m r j) (hx : x ≠ 0) :
    ∃ y : V K m r j, middlePair hm (vector x) (vector y) ≠ 0 := by
  classical
  obtain ⟨B,hj,d,hd,hc⟩ := alternating_pair_detection x hx
  have hy : restrict B.odd B.half d ∈ Vblock K B.odd B.half j := by
    rw [Vblock, ite_eq_left hj]
    exact hd.mem _
  let z : ↥(Vblock K (B.dual hm).odd (B.dual hm).half j) := ⟨_,hy⟩
  let y : V K m r j := Pi.single (B.dual hm) z
  have hh : vector y (B.dual hm) = restrict B.odd B.half d := by
    unfold vector y
    rw [Pi.single_eq_same]
  refine ⟨y, ?_⟩
  unfold middlePair
  rw [sum_eq_single B]
  · rw [hh]
    unfold blockPair
    simp_rw [opposite_sign B.size hy, mul_left_comm (vector x B _) ((-1 : K)^(B.half-j))]
    rw [← mul_sum]
    exact mul_ne_zero (by simp) hc
  · intro C _ hne
    have h : C.dual hm ≠ B.dual hm := by
      intro he
      apply hne
      simpa only [Block.dual_dual] using congrArg (fun D ↦ Block.dual D hm) he
    have hz : y (C.dual hm) = 0 := Pi.single_eq_of_ne h _
    have hz' : vector y (C.dual hm) = 0 := by unfold vector; rw [hz]; rfl
    rw [hz']
    exact sum_eq_zero fun A _ ↦ mul_zero _
  · simp

/-! ## Normalized construction and exact constants -/

omit [CharZero K] in
theorem contract_pair (hd : Diagram ((s.erase i).erase j) t d) (hne : i ≠ j)
    (ha : A ⊆ (s.erase i).erase j) :
    contract i j (pair i j d) A = 2 * d A := by
  have h₁ : i ∉ A := fun h ↦ (mem_erase.mp (mem_erase.mp (ha h)).2).1 rfl
  have h₂ : j ∉ A := fun h ↦ (mem_erase.mp (ha h)).1 rfl
  have e : ∀ k, k = i ∨ k = j → d (insert k A) = d A := by
    intro k hk
    apply hd.locality
    intro a h
    simp only [mem_erase, mem_insert] at h ⊢
    grind
  simp [contract, pair, bit, h₁, h₂, hne, hne.symm, e i (.inl rfl), e j (.inr rfl)]
  ring

omit [CharZero K] in
theorem Diagram.norm (hd : Diagram s t d) {j : ℕ} (hs : s.card = 2*(j+t)) :
    ∑ A ∈ s.powersetCard (j+t), d A * d A = (2 : K)^t * (2*j).choose j := by
  induction hd with
  | sym =>
    simp [hs, card_powersetCard, nsmul_eq_mul]
  | @alt s i k t f hi hk hne hf ih =>
    have hc : ((s.erase i).erase k).card = 2*(j+t) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hk⟩), card_erase_of_mem hi]
      omega
    rw [← Nat.add_assoc, alternating_pair_duality hi hk hne hf, pow_succ', mul_assoc,
      ← ih hc, mul_sum]
    apply sum_congr rfl
    intro A ha
    rw [contract_pair hf hne (mem_powersetCard.mp ha).1, mul_assoc]

/-- Insert the pairs and lift the remaining weight-zero monomial with
coefficient z. There are exactly (2j choose j) placements on free slots. -/
def construct (s : Finset ι) (b j : ℕ) (d : Finset ι → K) (z : K) : Tensor K s b :=
  (z / ((2*j).choose j : K)) • restrict s b d

omit [CharZero K] in
theorem construct_mem {j : ℕ} (hj : j ≤ b) (hd : Diagram s (b-j) d) (z : K) :
    construct s b j d z ∈ Vblock K s b j := by
  rw [Vblock, ite_eq_left hj]
  exact Submodule.smul_mem _ _ (hd.mem b)

theorem construct_coefficient (hs : s.card = 2*b) {j : ℕ} (hj : j ≤ b)
    (hd : Diagram s (b-j) d) (z : K) :
    coefficient (construct s b j d z) d = 2^(b-j) * z := by
  have hn : ((2*j).choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (by omega : j ≤ 2*j)).ne'
  have hh := hd.norm (j := j) (by omega)
  rw [Nat.add_sub_of_le hj, ← sum_coe_sort] at hh
  simp only [coefficient, construct, Pi.smul_apply, smul_eq_mul, restrict,
    mul_assoc, ← mul_sum, hh]
  field_simp

theorem construct_nonzero (hs : s.card = 2*b) {j : ℕ} (hj : j ≤ b)
    (hd : Diagram s (b-j) d) {z : K} (hz : z ≠ 0) : construct s b j d z ≠ 0 := by
  intro h
  have hc := construct_coefficient hs hj hd z
  rw [h] at hc
  exact (mul_ne_zero (pow_ne_zero (b-j) (by norm_num : (2 : K) ≠ 0)) hz)
    (by simpa [coefficient] using hc.symm)

/-- A nonzero weight-zero quadratic with image cXY gives c^j on the
selected 2j positions. The resulting class is pure, before taking spans. -/
theorem construct_pure (B : Block m r) {j : ℕ} (hj : j ≤ B.half)
    {d : Finset (Fin m) → K} (hd : Diagram B.odd (B.half-j) d) {c : K} (hc : c ≠ 0) :
    ∃ x : V K m r j, vector x B = construct B.odd B.half j d (c^j) ∧
      (∀ C, C ≠ B → vector x C = 0) ∧ x ≠ 0 ∧
      ∀ k : Fin (r+1), j < k.val → (decomposition K m r).symm (vector x) k = 0 := by
  classical
  let z : ↥(Vblock K B.odd B.half j) := ⟨_, construct_mem hj hd (c^j)⟩
  let x : V K m r j := Pi.single B z
  have he : vector x B = construct B.odd B.half j d (c^j) := by
    unfold vector x
    rw [Pi.single_eq_same]
  refine ⟨x,he,?_,?_,fun k hk ↦ pure_component x k hk.ne⟩
  · intro C h
    have h₀ : x C = 0 := Pi.single_eq_of_ne h _
    unfold vector
    rw [h₀]
    rfl
  · intro h
    apply construct_nonzero B.size hj hd (pow_ne_zero j hc)
    rw [← he, h]
    rfl

omit [CharZero K] in
/-- On each string the action of every determinant-one matrix is the
action on fully symmetric tensors on the free slots R, with the signed
pair factor d untouched. The identity holds on every weight, not just
in the middle. The constant word function restricted to p-subsets of R
is the symmetric sum with p X's. -/
theorem Diagram.symmetric_copy (hd : Diagram s t d) :
    ∃ R ⊆ s, R.card + 2*t = s.card ∧
      ∀ g : Mat K, g.det = 1 → ∀ p A, transform g s (p+t) d A =
        d A * transform g R p (fun _ ↦ 1) A := by
  induction hd with
  | sym s => exact ⟨s, Subset.refl _, by simp, by intros; simp⟩
  | @alt s i k t f hi hk hne hf ih =>
    obtain ⟨R, hr, hc, he⟩ := ih
    refine ⟨R, hr.trans ((erase_subset _ _).trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hk⟩), card_erase_of_mem hi] at hc
      have h := card_pos.mpr (show (s.erase i).Nonempty from ⟨k, mem_erase.mpr ⟨hne.symm,hk⟩⟩)
      rw [card_erase_of_mem hi] at h
      omega
    · intro g hg p A
      rw [← Nat.add_assoc, transform_pair g hg hi hk hne hf, he g hg, pair, mul_assoc]

/-- On the symmetric line, only complementary placements pair. -/
theorem symLift_pair (hs : s.card = 2*b) (z w : K) :
    blockPair hs (symLift K s b z) (symLift K s b w) = z*w / ((2*b).choose b : K) := by
  have hh := quotient_section (K := K) hs z
  simp only [coefficient, mul_one] at hh
  change ∑ A, symLift K s b z A * (w / (s.card.choose b : K)) = _
  rw [← sum_mul, hh, hs, mul_div_assoc]

/-- The generating tensors available at scale j, supported on one
Künneth block. The nonzero quadratic coefficient c is fixed throughout. -/
def generators (m r j : ℕ) (c : K) : Set (ExteriorZero K m r) :=
  {x | ∃ B : Block m r, j ≤ B.half ∧ ∃ d, Diagram B.odd (B.half-j) d ∧
     x B = construct B.odd B.half j d (c^j) ∧ ∀ C, C ≠ B → x C = 0}

/-- One fixed nonzero quadratic suffices for the whole isotypic layer.
The proof assembles the single-block products by finite linear combinations. -/
theorem span_constructions {j : ℕ} {c : K} (hc : c ≠ 0) (x : ExteriorZero K m r) :
    x ∈ Submodule.span K (generators m r j c) ↔ ∃ y : V K m r j, vector y = x := by
  classical
  let L := Submodule.span K (generators m r j c)
  constructor
  · intro hx
    suffices h : ∀ B, x B ∈ Vblock K B.odd B.half j from ⟨fun B ↦ ⟨_, h B⟩,rfl⟩
    intro B
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨C,hj,d,hd,he,hs⟩ := hz
      by_cases h : B = C
      · subst C
        rw [he]
        exact construct_mem hj hd _
      · rw [hs B h]
        exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
    | smul a z _ hz => exact Submodule.smul_mem _ _ hz
  · rintro ⟨y,rfl⟩
    have single (B : Block m r) (w : Tensor K B.odd B.half) (hw : w ∈ Vblock K B.odd B.half j) :
        (Pi.single B w : ExteriorZero K m r) ∈ L := by
      unfold Vblock at hw
      split at hw
      next hj =>
        induction hw using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨d,hd,rfl⟩ := hz
          have hn : ((2*j).choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr
            (Nat.choose_pos (by omega : j ≤ 2*j)).ne'
          apply lift_mem L _ _ (div_ne_zero (pow_ne_zero j hc) hn)
          apply Submodule.subset_span
          refine ⟨B,hj,d,hd,?_,?_⟩
          · rw [Pi.smul_apply, Pi.single_eq_same]
            rfl
          · intro C h
            rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
        | zero => simp
        | add z w _ _ hz hw =>
          have eq : (Pi.single B (z+w) : ExteriorZero K m r) = Pi.single B z + Pi.single B w := by
            funext C
            by_cases h : C = B
            · subst C; simp
            · simp [Pi.single_eq_of_ne h]
          rw [eq]
          exact L.add_mem hz hw
        | smul a z _ hz =>
          have eq : (Pi.single B (a • z) : ExteriorZero K m r) = a • Pi.single B z := by
            funext C
            by_cases h : C = B
            · subst C; simp
            · simp [Pi.single_eq_of_ne h]
          rw [eq]
          exact L.smul_mem _ hz
      next =>
        change w = 0 at hw
        rw [hw]
        simp
    have h : (∑ B, Pi.single B (vector y B) : ExteriorZero K m r) = vector y := by
      funext C
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single C (vector y)
    rw [← h]
    exact L.sum_mem (fun B _ ↦ single B _ (y B).property)

/-- Global form of the invariant claim used for reduction in §7. -/
theorem invariant_span_global (x : ExteriorZero K m r) :
    x ∈ Submodule.span K (generators m r 0 (1 : K)) ↔ ∀ B, Fixed (x B) := by
  rw [span_constructions one_ne_zero, invariant_iff_Vzero]

theorem u_zero_of_gt {j : ℕ} (h : min r (m-r) < j) : u m r j = 0 := by
  unfold u
  split
  · rw [Nat.choose_eq_zero_of_lt (show m < r+j by omega), zero_mul]
  · rfl

theorem last_scale (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    Vle K m r (min r (m-r)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [cumulative_dimension, u_zero_of_gt (Nat.lt_succ_self _), Nat.sub_zero, exterior_rank]

/-- Vanishing of every higher component is equivalent to membership in
the cumulative space, so the upper cutoff condition persists under span. -/
theorem mem_Vle_iff (x : ExteriorZero K m r) (j : ℕ) :
    x ∈ Vle K m r j ↔
      ∀ k : Fin (r+1), j < k.val → (decomposition K m r).symm x k = 0 := by
  constructor
  · rintro ⟨z,rfl⟩ k hk
    change (decomposition K m r).symm (∑ i, vector (z i)) k = 0
    rw [map_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    exact pure_component (z i) k (by omega)
  · intro hx
    by_cases h : j < r
    · let z := (decomposition K m r).symm x
      let f : Fin (j+1) → Fin (r+1) := fun i ↦ ⟨i.val,by omega⟩
      let w : Pieces K m r (j+1) := fun i ↦ z (f i)
      refine ⟨w, ?_⟩
      have he : (∑ k, vector (z k)) = x := (decomposition K m r).apply_symm_apply x
      change (∑ i, vector (z (f i))) = x
      refine Eq.trans ?_ he
      have hr : (∑ i, vector (z (f i))) =
          ∑ k : Fin (r+1) with k.val ≤ j, vector (z k) := by
        apply sum_bij (fun i _ ↦ f i)
        · intro i _
          simp only [mem_filter, mem_univ, true_and, f]
          omega
        · intro i _ l _ h
          have hv : (f i).val = (f l).val := congrArg Fin.val h
          exact Fin.ext hv
        · intro k hk
          exact ⟨⟨k.val, Nat.lt_succ_of_le (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩
        · intros; rfl
      rw [hr]
      apply sum_subset (filter_subset _ _)
      intro k h₁ h₂
      have hk : j < k.val := by simpa using h₂
      have hz : z k = 0 := hx k hk
      rw [hz]; rfl
    · have ht : Vle K m r j = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [cumulative_dimension, u_zero_of_gt (show min r (m-r) < j+1 by omega),
          Nat.sub_zero, exterior_rank]
      rw [ht]
      trivial

end Proofs.EllipticThresholds.ET_A2
