import Proofs.CMDegrees.CM_G4a_OrbitBounds
import Proofs.WeilRanks.W51_1_Diag
import Proofs.WeilRanks.W51_4_Bridge
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Rational Weil projection and the Hermitian lattice of an elliptic square

The two constructions use the same elementary trace and norm arithmetic.
The Weil projector is defined over ℚ before choosing a splitting field.
The elliptic calculations take place in the integral Hermitian model of NS.
-/

open scoped TensorProduct Matrix Classical
open Polynomial Specs.WeilType Proofs.WeilRanks.W51_1 WeilRanks.Thm51
noncomputable section

namespace Proofs.Shared.SH_G4

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-! ## The splitting element

Write r² = -d. The trace of (a+r)/(a-r) lies strictly between 1 and 2.
Consequently the quotient cannot have any positive power equal to one.
No squarefreeness or choice of a complex embedding is needed. -/

def integerPart (d : ℕ) : ℤ := d + 1

theorem integerPart_pos (d : ℕ) : 0 < integerPart d := by unfold integerPart; omega

def tauNorm (d : ℕ) : ℚ := (integerPart d : ℚ) ^ 2 + d

theorem tauNorm_pos (d : ℕ) : 0 < tauNorm d := by
  have ha := integerPart_pos d
  unfold tauNorm
  positivity

def ratioTrace (d : ℕ) : ℚ := 2 * ((integerPart d : ℚ) ^ 2 - d) / tauNorm d

theorem ratioTrace_bounds {d : ℕ} (hd : 0 < d) :
    1 < ratioTrace d ∧ ratioTrace d < 2 := by
  rw [ratioTrace, lt_div_iff₀ (tauNorm_pos d), div_lt_iff₀ (tauNorm_pos d)]
  unfold tauNorm integerPart
  push_cast
  have h : (0 : ℚ) < d := by exact_mod_cast hd
  constructor <;> nlinarith [sq_nonneg ((d : ℚ) - 1)]

section Interpolation
variable {K : Type*} [Field K] [Algebra ℚ K] {d n : ℕ} {r : K}

def τ (d : ℕ) (r : K) : K := (integerPart d : K) + r

theorem tau_mul (hr : r ^ 2 = -(d : K)) :
    τ d r * τ d (-r) = algebraMap ℚ K (tauNorm d) := by
  simp only [τ, tauNorm, map_add, map_pow, map_intCast, map_natCast]
  linear_combination -hr

theorem tau_ne_zero (hr : r ^ 2 = -(d : K)) : τ d r ≠ 0 ∧ τ d (-r) ≠ 0 := by
  have h : τ d r * τ d (-r) ≠ 0 := by
    rw [tau_mul hr]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (tauNorm_pos d).ne'
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

theorem ratioTrace_eq (hr : r ^ 2 = -(d : K)) :
    algebraMap ℚ K (ratioTrace d) = τ d r / τ d (-r) + (τ d r / τ d (-r))⁻¹ := by
  obtain ⟨ha,hb⟩ := tau_ne_zero hr
  rw [ratioTrace, map_div₀, ← tau_mul hr, inv_div]
  simp only [map_mul, map_ofNat, map_sub, map_pow, map_intCast, map_natCast]
  field_simp
  unfold τ
  linear_combination -2 * hr

theorem tau_ratio_not_root (hd : 0 < d) (hr : r ^ 2 = -(d : K)) {m : ℕ} (hm : 0 < m) :
    (τ d r / τ d (-r)) ^ m ≠ 1 := by
  intro he
  have h : IsIntegral ℤ (ratioTrace d) := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    rw [ratioTrace_eq hr]
    exact (IsIntegral.of_pow hm (by rw [he]; exact isIntegral_one)).add
      (IsIntegral.of_pow hm (by rw [inv_pow, he, inv_one]; exact isIntegral_one))
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨hl,hu⟩ := ratioTrace_bounds hd
  change (z : ℚ) = _ at hz
  rw [← hz] at hl hu
  have : (1 : ℤ) < z := by exact_mod_cast hl
  have : z < 2 := by exact_mod_cast hu
  omega

def weight (d n j : ℕ) (r : K) : K := τ d r ^ j * τ d (-r) ^ (2*n - j)

private theorem weight_ratio {j : ℕ} (hj : j ≤ 2*n) (hr : r ^ 2 = -(d : K)) :
    weight d n j r = (τ d r / τ d (-r)) ^ j * τ d (-r) ^ (2*n) := by
  rw [div_pow, show τ d (-r) ^ (2*n) = τ d (-r) ^ j * τ d (-r) ^ (2*n-j) by
        rw [← pow_add, Nat.add_sub_of_le hj], ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (tau_ne_zero hr).2)]
  rfl

theorem weight_distinct (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    {i j : ℕ} (hi : i ≤ 2*n) (hj : j ≤ 2*n) (he : weight d n i r = weight d n j r) :
    i = j := by
  rw [weight_ratio hi hr, weight_ratio hj hr] at he
  have e := mul_right_cancel₀ (pow_ne_zero _ (tau_ne_zero hr).2) he
  have hne := div_ne_zero (tau_ne_zero hr).1 (tau_ne_zero hr).2
  have aux {k l : ℕ} (h : k < l)
      (eq : (τ d r / τ d (-r)) ^ k = (τ d r / τ d (-r)) ^ l) : False := by
    apply tau_ratio_not_root hd hr (Nat.sub_pos_of_lt h)
    apply mul_left_cancel₀ (pow_ne_zero k hne)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, eq]
  exact le_antisymm (le_of_not_gt fun h => aux h e.symm) (le_of_not_gt fun h => aux h e)

/-- Integral coordinates make the polynomial independent of K and of the sign of r. -/
def weightInt (d n j : ℕ) : Zsqrtd (-(d : ℤ)) :=
  (⟨integerPart d, 1⟩ : Zsqrtd (-(d : ℤ))) ^ j * ⟨integerPart d, -1⟩ ^ (2*n-j)

def weightTrace (d n j : ℕ) : ℚ := 2 * ((weightInt d n j).re : ℚ)
def weightNorm (d n : ℕ) : ℚ := tauNorm d ^ (2*n)

private def evalRoot (hr : r ^ 2 = -(d : K)) : Zsqrtd (-(d : ℤ)) →+* K :=
  Zsqrtd.lift ⟨r, by simpa [sq] using hr⟩

omit [Algebra ℚ K] in
private theorem evalRoot_apply (hr : r ^ 2 = -(d : K)) (z : Zsqrtd (-(d : ℤ))) :
    evalRoot hr z = (z.re : K) + (z.im : K) * r := by
  rfl

omit [Algebra ℚ K] in
private theorem evalRoot_weight (hr : r ^ 2 = -(d : K)) (n j : ℕ) :
    evalRoot hr (weightInt d n j) = weight d n j r := by
  rw [weightInt, map_mul, map_pow, map_pow, evalRoot_apply, evalRoot_apply]
  simp [weight, τ]

theorem weightTrace_eq (hr : r ^ 2 = -(d : K)) {j : ℕ} (hj : j ≤ 2*n) :
    algebraMap ℚ K (weightTrace d n j) = weight d n j r + weight d n (2*n-j) r := by
  have he : weight d n (2*n-j) r = weight d n j (-r) := by
    rw [weight, weight, neg_neg, Nat.sub_sub_self hj, mul_comm]
  rw [he, ← evalRoot_weight hr, ← evalRoot_weight (show (-r)^2 = -(d : K) by rw [neg_sq, hr]),
    evalRoot_apply, evalRoot_apply, weightTrace, map_mul, map_ofNat, map_intCast]
  ring

theorem weightNorm_eq (hr : r ^ 2 = -(d : K)) {j : ℕ} (hj : j ≤ 2*n) :
    algebraMap ℚ K (weightNorm d n) = weight d n j r * weight d n (2*n-j) r := by
  rw [weightNorm, map_pow, ← tau_mul hr, mul_pow, weight, weight, Nat.sub_sub_self hj]
  calc
    _ = (τ d r ^ j * τ d r ^ (2*n-j)) * (τ d (-r) ^ (2*n-j) * τ d (-r) ^ j) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hj, Nat.sub_add_cancel hj]
    _ = _ := by ring

def weightQuad (d n j : ℕ) : ℚ[X] := X ^ 2 - C (weightTrace d n j) * X + C (weightNorm d n)

theorem weightQuad_eval (hr : r ^ 2 = -(d : K)) {j : ℕ} (hj : j ≤ 2*n) (z : K) :
    aeval z (weightQuad d n j) = (z - weight d n j r) * (z - weight d n (2*n-j) r) := by
  simp only [weightQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    weightTrace_eq hr hj, weightNorm_eq hr hj]
  ring

/-- Pair conjugate interpolation nodes. On the two extreme nodes, X times
the complementary root is the common norm. -/
def weilFactor (d n j : ℕ) : ℚ[X] :=
  weightQuad d n j * (C (weightTrace d n 0) - X) *
    C (((weightTrace d n 0 - weightTrace d n j) * weightNorm d n)⁻¹)

def generalWeilPoly (d n : ℕ) : ℚ[X] := ∏ j ∈ Finset.Ioo 0 (2*n), weilFactor d n j

theorem interpolate_mixed (hr : r ^ 2 = -(d : K)) {j : ℕ} (hj : 0 < j) (hj' : j < 2*n) :
    aeval (weight d n j r) (generalWeilPoly d n) = 0 := by
  rw [generalWeilPoly, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_Ioo.mpr ⟨hj,hj'⟩)
  rw [weilFactor, map_mul, map_mul, weightQuad_eval hr hj'.le]
  simp

theorem interpolate_pure (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    {k : ℕ} (hk : k = 0 ∨ k = 2*n) :
    aeval (weight d n k r) (generalWeilPoly d n) = 1 := by
  let z := weight d n k r
  let ι := algebraMap ℚ K
  have h0 : aeval z (weightQuad d n 0) = 0 := by
    rw [weightQuad_eval hr (Nat.zero_le _)]
    rcases hk with rfl | rfl <;> simp [z]
  have h0' : z ^ 2 - ι (weightTrace d n 0) * z + ι (weightNorm d n) = 0 := by
    simpa only [weightQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using h0
  rw [generalWeilPoly, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ioo.mp hj
  have hne : aeval z (weightQuad d n j) ≠ 0 := by
    rw [weightQuad_eval hr hj₁.le]
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> intro he <;>
      have := weight_distinct hd hr (by omega : k ≤ 2*n) (by omega) he <;> omega
  have hq : aeval z (weightQuad d n j) = (ι (weightTrace d n 0) - ι (weightTrace d n j)) * z := by
    simp only [weightQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, ι]
    unfold ι at h0'
    linear_combination h0'
  rw [hq] at hne
  have hnorm : ι (weightNorm d n) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (pow_ne_zero _ (tauNorm_pos d).ne')
  have hden := mul_ne_zero (left_ne_zero_of_mul hne) hnorm
  change aeval z (weilFactor d n j) = 1
  rw [weilFactor, map_mul, map_mul, hq, map_sub, aeval_X, aeval_C, aeval_C,
    map_inv₀, map_mul, map_sub]
  apply (mul_inv_eq_one₀ hden).mpr
  unfold ι at *
  linear_combination -(algebraMap ℚ K (weightTrace d n 0) - algebraMap ℚ K (weightTrace d n j)) * h0'

/-- Equality of polynomials, hence also equality on the Gaussian middle exterior power. -/
theorem generalWeilPoly_one (n : ℕ) :
    generalWeilPoly 1 n = Proofs.CMDegrees.CM_G4a.weilPoly n := by
  have h : tauNorm 1 = 5 := by norm_num [tauNorm, integerPart]
  unfold generalWeilPoly weilFactor weightQuad weightNorm
  rw [h]
  rfl

theorem gaussian_projector (n : ℕ) :
    aeval (Proofs.CMDegrees.CM_G4a.twoPlusI n) (generalWeilPoly 1 n) =
      Proofs.CMDegrees.CM_G4a.π_W n := by rw [generalWeilPoly_one]; rfl

end Interpolation

/-! ## Rational descent from the two top exterior lines -/

open OAI.AlgebraicGeometry.ComplexMultiplication

section Exterior

variable {K : Type} [Field K] [Algebra ℚ K] (I : ImaginaryQuadField K)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]
    {d n : ℕ} {r : K}

/-- Every presentation in the Weil type specification admits an integral radicand.
Scaling a generator of square -u/v by v gives square -uv. -/
theorem exists_integral_radicand :
    ∃ (d : ℕ) (r : K), 0 < d ∧ r ^ 2 = -(d : K) ∧ I.conj r = -r := by
  obtain ⟨α,q,hq,hc,hs⟩ := I.exists_neg_sq
  have hv : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hu : (q.num : ℚ) = q * q.den := (div_eq_iff hv.ne').mp (Rat.num_div_den q)
  have hu' : 0 < q.num := by
    have huq : 0 < (q.num : ℚ) := hu.symm ▸ mul_pos hq hv
    exact_mod_cast huq
  have hn : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hu'.le
  refine ⟨q.num.toNat * q.den, (q.den : K) * α, Nat.mul_pos (by omega) q.den_pos, ?_, ?_⟩
  · have hq' : (q.den : ℚ)^2 * (-q) = -((q.num.toNat * q.den : ℕ) : ℚ) := by
      push_cast
      rw [hn, hu]
      ring
    rw [mul_pow, hs]
    simpa only [map_mul, map_pow, map_neg, map_natCast] using congrArg (algebraMap ℚ K) hq'
  · rw [map_mul, map_natCast, hc, mul_neg]

theorem conj_root (hd : 0 < d) (hr : r ^ 2 = -(d : K)) : I.conj r = -r := by
  have hs : I.conj r ^ 2 = r ^ 2 := by rw [← map_pow, hr, map_neg, map_natCast]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left ?_
  intro hf
  obtain ⟨q,rfl⟩ := (I.fixed_iff_rat r).mp hf
  have he : q ^ 2 = -(d : ℚ) := (algebraMap ℚ K).injective (by
    rw [map_pow, map_neg, map_natCast, hr])
  have : (0 : ℚ) < d := by exact_mod_cast hd
  nlinarith [sq_nonneg q]

theorem conj_tau (hd : 0 < d) (hr : r ^ 2 = -(d : K)) :
    I.conj (τ d r) = τ d (-r) := by rw [τ, map_add, map_intCast, conj_root I hd hr]; rfl

include I in
theorem pure_weights_not_rat (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    (hn : 0 < n) (q : ℚ) :
    algebraMap ℚ K q ≠ weight d n 0 r ∧ algebraMap ℚ K q ≠ weight d n (2*n) r := by
  have he : weight d n (2*n) r ≠ weight d n 0 r := fun h =>
    (by omega : 2*n ≠ 0) (weight_distinct hd hr le_rfl (Nat.zero_le _) h)
  have hc : I.conj (weight d n (2*n) r) = weight d n 0 r := by
    simp [weight, conj_tau I hd hr]
  constructor
  · intro h
    apply he
    apply I.conj.injective
    rw [hc, ← h, I.conj.commutes]
  · intro h
    apply he
    rw [← hc, ← h, I.conj.commutes]

/-- On an eigenvector, evaluation of a rational polynomial commutes with scalar extension. -/
theorem polynomial_eigen {L U : Type*} [Field L] [Algebra ℚ L] [AddCommGroup U]
    [Module L U] [Module ℚ U] [IsScalarTower ℚ L U]
    (A : Module.End L U) (P : ℚ[X]) {z : L} {x : U} (hx : A x = z • x) :
    aeval A P x = (aeval z P : L) • x := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul]
  | add P Q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X,
      Module.End.mul_apply, hx, map_smul, ih, smul_smul, mul_comm]

variable (V)

def τStar (d n : ℕ) (r : K) : Module.End ℚ (⋀[ℚ]^(2*n) V) :=
  exteriorPower.map (2*n) (WeightOne.CM.scalarEndomorphism K (τ d r))

def π_W (d n : ℕ) (r : K) : Module.End ℚ (⋀[ℚ]^(2*n) V) :=
  aeval (τStar V d n r) (generalWeilPoly d n)

abbrev SplitMiddle (K : Type) [Field K] [Algebra ℚ K] (V : Type*) [AddCommGroup V]
    [Module ℚ V] (n : ℕ) := ⋀[K]^(2*n) (ExtE K V)

def τStarK (d n : ℕ) (r : K) : Module.End K (SplitMiddle K V n) :=
  exteriorPower.map (2*n) (actOnRight (τ d r))

def π_K (d n : ℕ) (r : K) : Module.End K (SplitMiddle K V n) :=
  aeval (τStarK V d n r) (generalWeilPoly d n)

variable {V}

def topLine {L U : Type*} [Field L] [AddCommGroup U] [Module L U]
    (n : ℕ) (P : Submodule L U) : Submodule L (⋀[L]^(2*n) U) :=
  LinearMap.range (exteriorPower.map (2*n) P.subtype)

def purePlaneK (V : Type*) [AddCommGroup V] [Module ℚ V] [Module K V]
    [IsScalarTower ℚ K V] (n : ℕ) : Submodule K (SplitMiddle K V n) :=
  topLine n (eigU K V) ⊔ topLine n (eigUbar I V)

/-- The rational form is defined by membership after extension, independently of τ. -/
def purePlane (V : Type*) [AddCommGroup V] [Module ℚ V] [Module K V]
    [IsScalarTower ℚ K V] (n : ℕ) : Submodule ℚ (⋀[ℚ]^(2*n) V) :=
  ((purePlaneK I V n).restrictScalars ℚ).comap (extWedgeBaseChange K V (2*n))

/-- The wedges with prescribed slots from the first embedding. -/
def slots (V : Type*) [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]
    (s : Finset (Fin (2*n))) : Submodule K (SplitMiddle K V n) :=
  Submodule.span K {w | ∃ v : Fin (2*n) → ExtE K V,
    (∀ i ∈ s, v i ∈ eigU K V) ∧ (∀ i ∉ s, v i ∈ eigUbar I V) ∧
    w = exteriorPower.ιMulti K _ v}

variable (V)

theorem slots_eigen (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (s : Finset (Fin (2*n))) :
    slots I V s ≤ (τStarK V d n r).eigenspace (weight d n s.card r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hp,hm,rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  rw [τStarK, exteriorPower.map_apply_ιMulti]
  let c (i : Fin (2*n)) := if i ∈ s then τ d r else τ d (-r)
  have he : actOnRight (τ d r) ∘ v = fun i => c i • v i := by
    funext i
    rw [Function.comp_apply]
    by_cases hi : i ∈ s
    · simpa [c, hi] using hp i hi (τ d r)
    · simpa [c, hi, conj_tau I hd hr] using hm i hi (τ d r)
  rw [he, AlternatingMap.map_smul_univ]
  congr 1
  rw [← Finset.prod_mul_prod_compl s]
  rw [Finset.prod_congr rfl (fun i hi => show c i = τ d r by simp [c, hi]),
    Finset.prod_congr (s₁ := sᶜ) rfl (fun i hi =>
      show c i = τ d (-r) by simp [c, Finset.mem_compl.mp hi])]
  simp [Finset.card_compl, weight]

private theorem top_slots (s : Finset (Fin (2*n))) (U : Submodule K (ExtE K V))
    (h : ∀ i, (if i ∈ s then eigU K V else eigUbar I V) = U) :
    topLine n U = slots I V s := by
  apply le_antisymm
  · rw [topLine, LinearMap.range_le_iff_comap, eq_top_iff, ← exteriorPower.ιMulti_span K (2*n) U]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, exteriorPower.map_apply_ιMulti]
    refine Submodule.subset_span ⟨_, ?_, ?_, rfl⟩
    · intro i hi
      rw [show eigU K V = U by simpa [hi] using h i]
      exact (v i).property
    · intro i hi
      rw [show eigUbar I V = U by simpa [hi] using h i]
      exact (v i).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hp,hm,rfl⟩
    have hv (i) : v i ∈ U := by
      rw [← h i]
      split
      · exact hp i ‹_›
      · exact hm i ‹_›
    refine ⟨exteriorPower.ιMulti K _ (fun i => (⟨v i, hv i⟩ : U)), ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    rfl

theorem pure_eigen (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (n : ℕ) :
    topLine n (eigU K V) ≤ (τStarK V d n r).eigenspace (weight d n (2*n) r) ∧
    topLine n (eigUbar I V) ≤ (τStarK V d n r).eigenspace (weight d n 0 r) := by
  rw [top_slots I V Finset.univ _ (by simp), top_slots I V ∅ (eigUbar I V) (by simp)]
  exact ⟨by simpa only [Finset.card_univ, Fintype.card_fin] using
    slots_eigen I V (n := n) hd hr Finset.univ, slots_eigen I V hd hr ∅⟩

variable {V}

theorem π_K_mixed (hr : r ^ 2 = -(d : K)) {j : ℕ} (hj : 0 < j) (hj' : j < 2*n)
    {x : SplitMiddle K V n} (hx : x ∈ (τStarK V d n r).eigenspace (weight d n j r)) :
    π_K V d n r x = 0 := by
  rw [π_K, polynomial_eigen _ _ (Module.End.mem_eigenspace_iff.mp hx),
    interpolate_mixed hr hj hj', zero_smul]

theorem π_K_fixes (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    {x : SplitMiddle K V n} (hx : x ∈ purePlaneK I V n) : π_K V d n r x = x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨hp,hm⟩ := pure_eigen I V hd hr n
  rw [π_K, map_add, polynomial_eigen _ _ (Module.End.mem_eigenspace_iff.mp (hp hu)),
    polynomial_eigen _ _ (Module.End.mem_eigenspace_iff.mp (hm hv)),
    interpolate_pure hd hr (Or.inr rfl), interpolate_pure hd hr (Or.inl rfl), one_smul, one_smul]

theorem π_K_range (V : Type*) [AddCommGroup V] [Module ℚ V] [Module K V]
    [IsScalarTower ℚ K V] (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (n : ℕ) :
    LinearMap.range (π_K V d n r) = purePlaneK I V n := by
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap, eq_top_iff, ← exteriorPower.ιMulti_span K (2*n) (ExtE K V)]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    have hs (i) : v i ∈ eigU K V ⊔ eigUbar I V := by
      rw [(isCompl_eigU_eigUbar I).sup_eq_top]
      trivial
    choose u hu w hw he using fun i => Submodule.mem_sup.mp (hs i)
    rw [show v = u + w by exact (funext he).symm, AlternatingMap.map_add_univ]
    apply Submodule.sum_mem
    intro s _
    have hm : exteriorPower.ιMulti K _ (s.piecewise u w) ∈ slots I V s := by
      refine Submodule.subset_span ⟨_, ?_, ?_, rfl⟩
      · intro i hi; simpa [Finset.piecewise, hi] using hu i
      · intro i hi; simpa [Finset.piecewise, hi] using hw i
    rw [Submodule.mem_comap]
    by_cases h : s = Finset.univ
    · subst s
      rw [← top_slots I V _ (eigU K V) (by simp)] at hm
      have hmem : _ ∈ purePlaneK I V n := Submodule.mem_sup_left hm
      rwa [π_K_fixes I hd hr hmem]
    by_cases h' : s = ∅
    · subst s
      rw [← top_slots I V _ (eigUbar I V) (by simp)] at hm
      have hmem : _ ∈ purePlaneK I V n := Submodule.mem_sup_right hm
      rwa [π_K_fixes I hd hr hmem]
    have hj := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h')
    have hj' : s.card < 2*n := lt_of_le_of_ne (by simpa using Finset.card_le_univ s)
      (fun he => h (Finset.eq_univ_of_card _ (by simpa using he)))
    rw [π_K_mixed hr hj hj' (slots_eigen I V hd hr s hm)]
    exact Submodule.zero_mem _
  · intro x hx
    exact ⟨x, π_K_fixes I hd hr hx⟩

/-- Naturality for the rational action and an arbitrary rational polynomial. -/
theorem baseChange_polynomial (d n : ℕ) (r : K) (P : ℚ[X]) (x : ⋀[ℚ]^(2*n) V) :
    extWedgeBaseChange K V (2*n) (aeval (τStar V d n r) P x) =
      aeval (τStarK V d n r) P (extWedgeBaseChange K V (2*n) x) := by
  have h (v : ⋀[ℚ]^(2*n) V) : extWedgeBaseChange K V (2*n) (τStar V d n r v) =
      τStarK V d n r (extWedgeBaseChange K V (2*n) v) := by
    have he := exteriorPowerBaseChangeEquiv_E_natural K V (2*n)
      (WeightOne.CM.scalarEndomorphism K (τ d r)) ((1 : K) ⊗ₜ[ℚ] v)
    rw [LinearMap.baseChange_tmul, exteriorPowerBaseChangeEquiv_E_tmul,
      exteriorPowerBaseChangeEquiv_E_tmul, one_smul, one_smul] at he
    exact he
  induction P using Polynomial.induction_on generalizing x with
  | C a => simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
  | add P Q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, ih, h]

private theorem extension_injective (K : Type) [Field K] [Algebra ℚ K] (k : ℕ) :
    Function.Injective (extWedgeBaseChange K V k) := by
  intro x y h
  have ht : (1 : K) ⊗ₜ[ℚ] x = (1 : K) ⊗ₜ[ℚ] y := by
    apply (exteriorPowerBaseChangeEquiv_E K V k).injective
    rw [exteriorPowerBaseChangeEquiv_E_tmul, exteriorPowerBaseChangeEquiv_E_tmul, h]
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  have := congrArg (fun t => TensorProduct.lid ℚ (⋀[ℚ]^k V)
    (TensorProduct.map φ LinearMap.id t)) ht
  simpa only [TensorProduct.map_tmul, hφ, LinearMap.id_apply, TensorProduct.lid_tmul,
    one_smul] using this

theorem π_W_mem (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (x : ⋀[ℚ]^(2*n) V) :
    π_W V d n r x ∈ purePlane I V n := by
  change extWedgeBaseChange K V (2*n) (π_W V d n r x) ∈ purePlaneK I V n
  rw [π_W, baseChange_polynomial, ← π_K_range I V hd hr]
  exact LinearMap.mem_range_self (π_K V d n r) _

theorem π_W_fixes (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    {x : ⋀[ℚ]^(2*n) V} (hx : x ∈ purePlane I V n) : π_W V d n r x = x := by
  apply extension_injective K (2*n)
  rw [π_W, baseChange_polynomial]
  exact π_K_fixes I hd hr hx

variable (V)

theorem π_W_range (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (n : ℕ) :
    LinearMap.range (π_W V d n r) = purePlane I V n := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact π_W_mem I hd hr x
  · intro x hx
    exact ⟨x,π_W_fixes I hd hr hx⟩

include I in
theorem π_W_idempotent (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (n : ℕ) :
    (π_W V d n r).comp (π_W V d n r) = π_W V d n r :=
  LinearMap.ext fun x => π_W_fixes I hd hr (π_W_mem I hd hr x)

private theorem split_dimensions (hV : Module.finrank K V = 2*n) [Module.Finite ℚ V] :
    Module.finrank K (eigU K V) = 2*n ∧ Module.finrank K (eigUbar I V) = 2*n := by
  have : Module.Finite K (ExtE K V) := finite_extE
  have h := Submodule.finrank_sup_add_finrank_inf_eq (eigU K V) (eigUbar I V)
  have hs := isCompl_eigU_eigUbar (V := V) I
  rw [hs.sup_eq_top, hs.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    ← finrank_eigU_eq_finrank_eigUbar I] at h
  have hb : Module.finrank K (ExtE K V) = Module.finrank ℚ V := Module.finrank_baseChange
  rw [hb, ← Module.finrank_mul_finrank ℚ K V, I.finrank_eq_two, hV] at h
  rw [← finrank_eigU_eq_finrank_eigUbar I]
  omega

private theorem disjoint_eigen {L U : Type*} [Field L] [AddCommGroup U] [Module L U]
    (A : Module.End L U) {a b : L} (h : a ≠ b) :
    Disjoint (A.eigenspace a) (A.eigenspace b) := by
  rw [Submodule.disjoint_def]
  intro x ha hb
  have hx : (a - b) • x = 0 := by
    rw [sub_smul, ← Module.End.mem_eigenspace_iff.mp ha, ← Module.End.mem_eigenspace_iff.mp hb,
      sub_self]
  exact (smul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)

theorem purePlane_finrank (hn : 0 < n) (hV : Module.finrank K V = 2*n) :
    Module.finrank ℚ (purePlane I V n) = 2 := by
  obtain ⟨d,r,hd,hr,_⟩ := exists_integral_radicand I
  have : Module.Finite ℚ V := FiniteDimensional.of_finrank_pos (by
    rw [← Module.finrank_mul_finrank ℚ K V, I.finrank_eq_two, hV]; omega)
  have : Module.Finite K (ExtE K V) := finite_extE
  let e := exteriorPowerBaseChangeEquiv_E K V (2*n)
  have he : e.toLinearMap.comp ((π_W V d n r).baseChange K) =
      (π_K V d n r).comp e.toLinearMap := by
    apply ((Module.finBasis ℚ (⋀[ℚ]^(2*n) V)).baseChange K).ext
    intro i
    simp only [e, LinearMap.comp_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, exteriorPowerBaseChangeEquiv_E_tmul, one_smul, π_W, π_K,
      baseChange_polynomial]
  have hdis : Disjoint (topLine n (eigU K V)) (topLine n (eigUbar I V)) := by
    obtain ⟨hp,hm⟩ := pure_eigen I V hd hr n
    exact (disjoint_eigen _ (fun hh => (by omega : 2*n ≠ 0)
      (weight_distinct hd hr le_rfl (Nat.zero_le _) hh))).mono hp hm
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (topLine n (eigU K V)) (topLine n (eigUbar I V))
  obtain ⟨hp,hm⟩ := split_dimensions I V hV
  rw [hdis.eq_bot, finrank_bot, add_zero,
      show Module.finrank K (topLine n (eigU K V)) = 1 from
        HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank _ _ _ _ hp,
      show Module.finrank K (topLine n (eigUbar I V)) = 1 from
        HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank _ _ _ _ hm] at h
  rw [← π_W_range I V hd hr n, finrank_range_baseChange K, ← e.finrank_map_eq,
    ← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _ e.range,
    π_K_range I V hd hr]
  exact h

variable {V}

/-- There is no rational eigenline in the plane. Its two roots are exchanged by conjugation. -/
theorem detected_independent (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (hn : 0 < n)
    {y : ⋀[ℚ]^(2*n) V} (hy : y ∈ purePlane I V n) (hne : y ≠ 0) :
    τStar V d n r y ∉ ℚ ∙ y := by
  intro ht
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp ht
  let f := extWedgeBaseChange K V (2*n)
  have hf : f y ≠ 0 := fun h => hne (extension_injective K (2*n) (h.trans (map_zero f).symm))
  have he : τStarK V d n r (f y) = algebraMap ℚ K q • f y := by
    have h := baseChange_polynomial d n r X y
    rw [aeval_X, aeval_X, ← hq, map_smul] at h
    rw [IsScalarTower.algebraMap_smul]
    exact h.symm
  have hz : aeval (τStarK V d n r) (weightQuad d n 0) (f y) = 0 := by
    change f y ∈ purePlaneK I V n at hy
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hy
    obtain ⟨hp,hm⟩ := pure_eigen I V hd hr n
    rw [← huv, map_add, polynomial_eigen _ _ (Module.End.mem_eigenspace_iff.mp (hp hu)),
      polynomial_eigen _ _ (Module.End.mem_eigenspace_iff.mp (hm hv)),
      weightQuad_eval hr (Nat.zero_le _), weightQuad_eval hr (Nat.zero_le _)]
    simp
  rw [polynomial_eigen _ _ he, weightQuad_eval hr (Nat.zero_le _), Nat.sub_zero] at hz
  obtain ⟨h₀,h₁⟩ := pure_weights_not_rat I hd hr hn q
  exact (smul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₀) (sub_ne_zero.mpr h₁)) hf) hz

theorem τStar_mem (hd : 0 < d) (hr : r ^ 2 = -(d : K))
    {y : ⋀[ℚ]^(2*n) V} (hy : y ∈ purePlane I V n) : τStar V d n r y ∈ purePlane I V n := by
  change extWedgeBaseChange K V (2*n) y ∈ purePlaneK I V n at hy
  change extWedgeBaseChange K V (2*n) (τStar V d n r y) ∈ purePlaneK I V n
  have h := baseChange_polynomial d n r X y
  rw [aeval_X, aeval_X] at h
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hy
  obtain ⟨hp,hm⟩ := pure_eigen I V hd hr n
  rw [h, ← huv, map_add, Module.End.mem_eigenspace_iff.mp (hp hu),
    Module.End.mem_eigenspace_iff.mp (hm hv)]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)

theorem span_projected (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (hn : 0 < n)
    (hV : Module.finrank K V = 2*n) (x : ⋀[ℚ]^(2*n) V) (hx : π_W V d n r x ≠ 0) :
    Submodule.span ℚ {π_W V d n r x, τStar V d n r (π_W V d n r x)} = purePlane I V n := by
  have : Module.Finite ℚ V := FiniteDimensional.of_finrank_pos (by
    rw [← Module.finrank_mul_finrank ℚ K V, I.finrank_eq_two, hV]; omega)
  let y := π_W V d n r x
  have hy : y ∈ purePlane I V n := π_W_mem I hd hr x
  have ht := τStar_mem I hd hr hy
  rw [Submodule.span_insert]
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)
  · have hlt : ℚ ∙ y < ℚ ∙ y ⊔ ℚ ∙ τStar V d n r y := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro e
      apply detected_independent I hd hr hn hy hx
      rw [e]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton (show y ≠ 0 from hx)] at h
    rw [purePlane_finrank I V hn hV]
    exact h

/-- A single detected vector generates the plane inside any pullback-stable subspace.
Stability under the projector follows from rational polynomial evaluation. -/
theorem plane_le_of_detected (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (hn : 0 < n)
    (hV : Module.finrank K V = 2*n) (U : Submodule ℚ (⋀[ℚ]^(2*n) V))
    (hs : ∀ x ∈ U, τStar V d n r x ∈ U) (x : ⋀[ℚ]^(2*n) V) (hx : x ∈ U)
    (hne : π_W V d n r x ≠ 0) : purePlane I V n ≤ U := by
  have stable (P : ℚ[X]) (z : ⋀[ℚ]^(2*n) V) (hz : z ∈ U) :
      aeval (τStar V d n r) P z ∈ U := by
    induction P using Polynomial.induction_on generalizing z with
    | C a => rw [aeval_C, Module.algebraMap_end_apply]; exact U.smul_mem a hz
    | add P Q hp hq => rw [map_add, LinearMap.add_apply]; exact U.add_mem (hp z hz) (hq z hz)
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X, Module.End.mul_apply]
      exact ih _ (hs _ hz)
  have hy : π_W V d n r x ∈ U := stable (generalWeilPoly d n) x hx
  rw [← span_projected I hd hr hn hV x hne, Submodule.span_insert]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hs _ hy))

/-- The projector on the actual rational middle exterior power. The plane is the descent
of the sum of the two top lines. The mixed vanishing holds on entire eigenspaces. -/
theorem general_weil_projector (V : Type*) [AddCommGroup V] [Module ℚ V] [Module K V]
    [IsScalarTower ℚ K V] (hd : 0 < d) (hr : r ^ 2 = -(d : K)) (hn : 0 < n)
    (hV : Module.finrank K V = 2*n) :
    aeval (τ d r ^ (2*n)) (generalWeilPoly d n) = 1 ∧
    aeval (I.conj (τ d r) ^ (2*n)) (generalWeilPoly d n) = 1 ∧
    (∀ j, 0 < j → j < 2*n →
      (τStarK V d n r).eigenspace (weight d n j r) ≤ LinearMap.ker (π_K V d n r)) ∧
    (∀ y ∈ purePlaneK I V n, π_K V d n r y = y) ∧
    (∀ y ∈ purePlane I V n, π_W V d n r y = y) ∧
    (π_W V d n r).comp (π_W V d n r) = π_W V d n r ∧
    LinearMap.range (π_W V d n r) = purePlane I V n ∧
    Module.finrank ℚ (purePlane I V n) = 2 ∧
    ∀ x, π_W V d n r x ≠ 0 →
      Submodule.span ℚ {π_W V d n r x, τStar V d n r (π_W V d n r x)} = purePlane I V n := by
  refine ⟨?_, ?_, fun j hj hj' _ hx => π_K_mixed hr hj hj' hx,
    fun _ hy => π_K_fixes I hd hr hy, fun _ hy => π_W_fixes I hd hr hy,
    π_W_idempotent I V hd hr n, π_W_range I V hd hr n, purePlane_finrank I V hn hV,
    span_projected I hd hr hn hV⟩
  · simpa [weight] using interpolate_pure (n := n) hd hr (Or.inr rfl)
  · simpa [weight, conj_tau I hd hr] using interpolate_pure (n := n) hd hr (Or.inl rfl)

end Exterior

/-- A Weil-type datum needs no extra dimension, splitting, or non-torsion hypothesis. -/
theorem weilTypeDatum_projector {n : ℕ} (W : WeilTypeDatum n) :
    let U := W.A.variety.rationalCohomology 1
    ∃ (d : ℕ) (r : W.E), 0 < d ∧ r ^ 2 = -(d : W.E) ∧
      LinearMap.range (π_W U d n r) = purePlane W.quad U n ∧
      Module.finrank ℚ (purePlane W.quad U n) = 2 ∧
      ∀ x, π_W U d n r x ≠ 0 →
        Submodule.span ℚ {π_W U d n r x, τStar U d n r (π_W U d n r x)} =
          purePlane W.quad U n := by
  let U := W.A.variety.rationalCohomology 1
  obtain ⟨d,r,hd,hr,_⟩ := exists_integral_radicand W.quad
  have hn : 0 < n := lt_of_lt_of_le (by decide) W.hn
  have hU : Module.finrank W.E U = 2*n := by
    have h := finrank_h1_eq W
    rw [← Module.finrank_mul_finrank ℚ W.E _, W.quad.finrank_eq_two] at h
    unfold U
    omega
  exact ⟨d,r,hd,hr,π_W_range W.quad U hd hr n, purePlane_finrank W.quad U hn hU,
    span_projected W.quad hd hr hn hU⟩

/-! ## The integral Hermitian model of the elliptic square

The order has basis 1, ω with ω² = tω - N. We use the sign convention in
which the diagonal and the graph have upper-right entries 1 and φ. Changing
the signs of both off-diagonal entries preserves all the pairings. -/

structure ImaginaryOrder where
  t : ℤ
  N : ℤ
  negative : t ^ 2 - 4 * N < 0

def ImaginaryOrder.disc (O : ImaginaryOrder) : ℤ := O.t ^ 2 - 4 * O.N

abbrev ImaginaryOrder.R (O : ImaginaryOrder) := QuadraticAlgebra ℤ (-O.N) O.t

open QuadraticAlgebra (norm trace)

variable {O : ImaginaryOrder}

theorem omega_eq (O : ImaginaryOrder) :
    let ω : O.R := QuadraticAlgebra.omega
    ω ^ 2 - (O.t : O.R) * ω + (O.N : O.R) = 0 := by
  dsimp
  ext <;> simp [sq, QuadraticAlgebra.omega]

/-- The discriminant of the basis (1, β) is the square of its index times Δ. -/
theorem trace_norm_discriminant (β : O.R) :
    trace β ^ 2 - 4 * norm β = β.im ^ 2 * O.disc := by
  rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def, ImaginaryOrder.disc]
  ring

theorem norm_nonneg (β : O.R) : 0 ≤ norm β := by
  have hd : O.disc < 0 := O.negative
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β.im) hd.le
  rw [← trace_norm_discriminant] at h
  nlinarith [sq_nonneg (trace β)]

/-- Coordinates (a, b, β) for the Hermitian lattice, with componentwise addition. -/
abbrev H2 (O : ImaginaryOrder) := ℤ × ℤ × O.R

def hermitianMatrix (M : H2 O) : Matrix (Fin 2) (Fin 2) O.R :=
  !![(M.1 : O.R), M.2.2; star M.2.2, (M.2.1 : O.R)]

theorem hermitianMatrix_isHermitian (M : H2 O) : (hermitianMatrix M).IsHermitian := by
  change (hermitianMatrix M)ᴴ = hermitianMatrix M
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [hermitianMatrix]

/-- The triple coordinates cover exactly the Hermitian matrices, with no redundancy. -/
theorem hermitianMatrix_bijective (O : ImaginaryOrder) :
    Function.Bijective (fun M : H2 O =>
      (⟨hermitianMatrix M, hermitianMatrix_isHermitian M⟩ :
        {A : Matrix (Fin 2) (Fin 2) O.R // A.IsHermitian})) := by
  have hr (a : ℤ) : (a : O.R).re = a := rfl
  constructor
  · intro M L h
    have he : hermitianMatrix M = hermitianMatrix L := congrArg Subtype.val h
    apply Prod.ext
    · simpa [hermitianMatrix, hr] using congrArg (fun A => (A 0 0).re) he
    apply Prod.ext
    · simpa [hermitianMatrix, hr] using congrArg (fun A => (A 1 1).re) he
    · exact congrArg (fun A => A 0 1) he
  · rintro ⟨A,hA⟩
    have hs (i j : Fin 2) : star (A j i) = A i j :=
      congrArg (fun B : Matrix (Fin 2) (Fin 2) O.R => B i j) (show Aᴴ = A from hA)
    have hdiag (i : Fin 2) : ((A i i).re : O.R) = A i i := by
      have hi := congrArg QuadraticAlgebra.im (hs i i)
      rw [QuadraticAlgebra.im_star] at hi
      apply QuadraticAlgebra.ext
      · rfl
      · change 0 = (A i i).im
        omega
    refine ⟨((A 0 0).re, (A 1 1).re, A 0 1), Subtype.ext ?_⟩
    change hermitianMatrix ((A 0 0).re, (A 1 1).re, A 0 1) = A
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · rfl
    · exact hs 1 0
    · exact hdiag 1

/-- The integral symmetric intersection form. -/
def inter (O : ImaginaryOrder) : H2 O →ₗ[ℤ] H2 O →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun M L : H2 O =>
    M.1 * L.2.1 + L.1 * M.2.1 - trace (M.2.2 * star L.2.2))
    (by intros; simp [add_mul, mul_add]; ring)
    (by
      intro c M L
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm,
        map_smul, smul_sub, smul_add])
    (by intros; simp [add_mul, mul_add]; ring)
    (by
      intro c M L
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, star_zsmul,
        map_smul, smul_sub, smul_add])

theorem inter_eq (M L : H2 O) :
    inter O M L = M.1 * L.2.1 + L.1 * M.2.1 - trace (M.2.2 * star L.2.2) := rfl

theorem inter_comm (M L : H2 O) : inter O M L = inter O L M := by
  simp only [inter_eq, QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

theorem inter_self (M : H2 O) :
    inter O M M = 2 * (M.1 * M.2.1 - norm M.2.2) := by
  simp only [inter_eq, QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    QuadraticAlgebra.norm_def]
  ring

def axis₁ (O : ImaginaryOrder) : H2 O := (0,1,0)
def axis₂ (O : ImaginaryOrder) : H2 O := (1,0,0)
def diagonal (O : ImaginaryOrder) : H2 O := (1,1,1)
def graph (φ : O.R) : H2 O := (norm φ,1,φ)

def degH (M : H2 O) : ℤ := inter O (axis₁ O + axis₂ O) M

theorem degH_eq (M : H2 O) : degH M = M.1 + M.2.1 := by
  simp [degH, axis₁, axis₂, inter_eq, add_comm]

theorem graph_degree (φ : O.R) : degH (graph φ) = norm φ + 1 := degH_eq _

theorem positive_cone (M : H2 O) (hs : 0 < inter O M M) :
    0 < degH M ↔ 0 < M.1 ∧ 0 < M.2.1 ∧ norm M.2.2 < M.1 * M.2.1 := by
  rw [inter_self] at hs
  rw [degH_eq]
  have h : norm M.2.2 < M.1 * M.2.1 := by omega
  rcases (mul_pos_iff.mp ((norm_nonneg M.2.2).trans_lt h)) with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega

/-- Order the two axes as E × 0, 0 × E, followed by the diagonal and the graph. -/
def graphClasses (φ : O.R) : Fin 4 → H2 O := ![axis₁ O, axis₂ O, diagonal O, graph φ]

def graphGram (φ : O.R) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => inter O (graphClasses φ i) (graphClasses φ j)

def frobeniusMatrix (q t : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, q;
     1, 0, 1, 1;
     1, 1, 0, q + 1 - t;
     q, 1, q + 1 - t, 0]

theorem graphGram_eq (φ : O.R) :
    graphGram φ = frobeniusMatrix (norm φ) (trace φ) := by
  have hr : (1 : O.R).re = 1 := rfl
  have hi : (1 : O.R).im = 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hr, hi, graphGram, graphClasses, axis₁, axis₂, diagonal, graph, frobeniusMatrix, inter_eq,
      QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring

theorem frobeniusMatrix_det (q t : ℤ) : (frobeniusMatrix q t).det = t ^ 2 - 4*q := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [frobeniusMatrix, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

theorem graphGram_det (φ : O.R) : (graphGram φ).det = trace φ ^ 2 - 4 * norm φ := by
  rw [graphGram_eq, frobeniusMatrix_det]

/-- No Hasse bound is needed, including at 2. If a² = 4p, first divide a by 2. -/
theorem prime_discriminant_ne_zero {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ^ 2 - 4 * (p : ℤ) ≠ 0 := by
  intro h
  have h₂ : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : (2 : ℤ) ∣ a ^ 2 := ⟨2 * p, by linarith⟩
  obtain ⟨b,rfl⟩ := h₂.dvd_of_dvd_pow hd
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨b, by nlinarith⟩

theorem frobenius_det {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (frobeniusMatrix p a).det = a ^ 2 - 4 * (p : ℤ) ∧ (frobeniusMatrix p a).det ≠ 0 := by
  rw [frobeniusMatrix_det]
  exact ⟨rfl, prime_discriminant_ne_zero hp a⟩

theorem frobenius_graph {p : ℕ} (hp : p.Prime) (a : ℤ) (φ : O.R)
    (hq : norm φ = p) (ht : trace φ = a) :
    graphGram φ = frobeniusMatrix p a ∧ (graphGram φ).det = a ^ 2 - 4 * (p : ℤ) ∧
    (graphGram φ).det ≠ 0 ∧ degH (graph φ) = (p : ℤ) + 1 := by
  rw [graphGram_eq, graph_degree, hq, ht]
  exact ⟨rfl, (frobenius_det hp a).1, (frobenius_det hp a).2, rfl⟩

/-- Integral NS calculations in the product-polarization Hermitian coordinates. -/
theorem elliptic_square_ns_hermitian (M L : H2 O) (φ : O.R) :
    (hermitianMatrix M).IsHermitian ∧
    degH M = M.1 + M.2.1 ∧
    inter O M L = M.1 * L.2.1 + L.1 * M.2.1 - trace (M.2.2 * star L.2.2) ∧
    inter O M M = 2 * (M.1 * M.2.1 - norm M.2.2) ∧
    (0 < inter O M M →
      (0 < degH M ↔ 0 < M.1 ∧ 0 < M.2.1 ∧ norm M.2.2 < M.1 * M.2.1)) ∧
    graphGram φ = frobeniusMatrix (norm φ) (trace φ) ∧
    degH (graph φ) = norm φ + 1 ∧ (graphGram φ).det = trace φ ^ 2 - 4 * norm φ ∧
    (∀ p : ℕ, p.Prime → norm φ = p → (graphGram φ).det ≠ 0 ∧
      degH (graph φ) = (p : ℤ) + 1) := by
  refine ⟨hermitianMatrix_isHermitian M, degH_eq M, inter_eq M L, inter_self M,
    positive_cone M, graphGram_eq φ, graph_degree φ, graphGram_det φ, ?_⟩
  exact fun _ hp hq => (frobenius_graph hp (trace φ) φ hq rfl).2.2

/-! ## The ordinary prime and the order discriminant -/

theorem prime_dvd_disc_imp_trace {p : ℕ} (hp : p.Prime) {a Δ : ℤ}
    (hdiv : Δ ∣ a ^ 2 - 4 * (p : ℤ)) (hΔ : (p : ℤ) ∣ Δ) : (p : ℤ) ∣ a := by
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
  have h := dvd_add (dvd_trans hΔ hdiv) (dvd_mul_left (p : ℤ) 4)
  rwa [sub_add_cancel] at h

/-- The ordinary trace excludes p from every divisor of the Frobenius discriminant. -/
theorem ord_elliptic_disc_coprime_p {p : ℕ} (hp : p.Prime) {a Δ : ℤ}
    (hdiv : Δ ∣ a ^ 2 - 4 * (p : ℤ)) (ha : ¬(p : ℤ) ∣ a) : ¬(p : ℤ) ∣ Δ :=
  fun hΔ => ha (prime_dvd_disc_imp_trace hp hdiv hΔ)

theorem ord_frobenius_disc {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a) :
    ¬(p : ℤ) ∣ 4 * (p : ℤ) - a ^ 2 := by
  apply ord_elliptic_disc_coprime_p hp _ ha
  exact ⟨-1, by ring⟩

theorem ord_conductor_disc {p : ℕ} (hp : p.Prime) {a Δ : ℤ}
    (hf : ∃ f : ℤ, f ≠ 0 ∧ a ^ 2 - 4 * (p : ℤ) = f ^ 2 * Δ) :
    ((p : ℤ) ∣ Δ → (p : ℤ) ∣ a) ∧
    (¬(p : ℤ) ∣ a → ¬(p : ℤ) ∣ Δ ∧ ¬(p : ℤ) ∣ 4 * (p : ℤ) - a ^ 2) := by
  obtain ⟨f,_,he⟩ := hf
  have hdiv : Δ ∣ a ^ 2 - 4 * (p : ℤ) := ⟨f ^ 2, he.trans (mul_comm _ _)⟩
  exact ⟨prime_dvd_disc_imp_trace hp hdiv,
    fun ha => ⟨ord_elliptic_disc_coprime_p hp hdiv ha, ord_frobenius_disc hp ha⟩⟩

/-- In order coordinates even the conductor relation follows from trace and norm. -/
theorem ord_order_disc {p : ℕ} (hp : p.Prime) (φ : O.R)
    (hq : norm φ = p) (ha : ¬(p : ℤ) ∣ trace φ) : ¬(p : ℤ) ∣ O.disc := by
  apply ord_elliptic_disc_coprime_p hp _ ha
  rw [← hq, trace_norm_discriminant]
  exact dvd_mul_left _ _

end Proofs.Shared.SH_G4
