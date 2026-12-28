import Proofs.CMDegrees.CM_G2_WirtingerComass
import Proofs.WeilRanks.WR_G2_ProjectionPositivity
import Proofs.CMDegrees.CM_G6_OrbitAssembly
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Wirtinger bounds, the Weil cone and detection on components

The Hermitian convention is linear in the first variable. In particular the
upper right entry multiplies `x₁ * conj y₂`, and the null phase has a minus sign.
-/

open scoped ComplexConjugate Classical Topology ComplexOrder Matrix
open Matrix
open Proofs.CMDegrees Proofs.WeilRanks Specs.WeilType

noncomputable section
namespace Proofs.Shared.SH_G1

/-! ## Hermitian restrictions and Wirtinger bounds -/

abbrev Form₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- The two-generator restriction in the equal-diagonal normalization. -/
def block (t : ℝ) (u : ℂ) : Form₂ := !![(t : ℂ), u; conj u, (t : ℂ)]

/-- Half the trace. Individual Gram summands can have unequal diagonals. -/
def mass (H : Form₂) : ℝ := ((H 0 0).re + (H 1 1).re) / 2

@[simp] lemma mass_block (t : ℝ) (u : ℂ) : mass (block t u) = t := by simp [mass, block]

def coords (x : ℂ × ℂ) : Fin 2 → ℂ := ![x.1, x.2]

/-- Linear in x, conjugate-linear in y. In matrix notation xᵀ H conj(y). -/
def val (H : Form₂) (x y : ℂ × ℂ) : ℂ := coords x ⬝ᵥ H *ᵥ star (coords y)

/-- Null vector (1, λ) has λ = -u/‖u‖, for upper right entry u. -/
def phase (u : ℂ) : ℂ := -u / (‖u‖ : ℂ)

lemma norm_phase {u : ℂ} (hu : u ≠ 0) : ‖phase u‖ = 1 := by
  rw [phase, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hu)]

lemma mul_conj_phase (u : ℂ) : u * conj (phase u) = -(‖u‖ : ℂ) := by
  by_cases h : u = 0
  · simp [h]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [phase, map_div₀, map_neg, Complex.conj_ofReal, ← mul_div_assoc, mul_neg,
    Complex.mul_conj', div_eq_iff hn]
  ring

theorem val_nonneg {H : Form₂} (hH : H.PosSemidef) (x : ℂ × ℂ) : 0 ≤ val H x x := by
  simpa only [val, star_star] using hH.dotProduct_mulVec_nonneg (star (coords x))

/-- Zero diagonal value is equivalent to annihilation by the matrix
on the conjugated coordinate column, hence vanishing against every test vector. -/
theorem val_zero_iff {H : Form₂} (hH : H.PosSemidef) (x : ℂ × ℂ) :
    val H x x = 0 ↔ H *ᵥ star (coords x) = 0 := by
  simpa only [val, star_star] using
    (hH.dotProduct_mulVec_zero_iff (x := star (coords x)))

lemma val_unit {H : Form₂} (hH : H.IsHermitian) {w : ℂ} (hw : ‖w‖ = 1) :
    val H (1,w) (1,w) = ↑(2 * (mass H + (H 0 1 * conj w).re)) := by
  have hdiag (i : Fin 2) : ((H i i).re : ℂ) = H i i :=
    Complex.conj_eq_iff_re.mp (hH.apply i i)
  have h10 : conj (H 0 1) = H 1 0 := hH.apply 1 0
  have hww : w * conj w = 1 := by rw [Complex.mul_conj', hw]; simp
  have hv : val H (1,w) (1,w) =
      H 0 0 + H 1 1 * (w * conj w) + (H 0 1 * conj w + conj (H 0 1 * conj w)) := by
    simp [val, coords, dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  rw [hv, hww, mul_one, Complex.add_conj, mass]
  push_cast
  rw [hdiag, hdiag]
  ring

/-- The unit vector with the adverse phase tests the sharp half-trace bound. -/
theorem offdiag_le_mass {H : Form₂} (hH : H.PosSemidef) : ‖H 0 1‖ ≤ mass H := by
  by_cases h : H 0 1 = 0
  · rw [h, norm_zero, mass]
    exact div_nonneg (add_nonneg (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 0))).1
      (Complex.nonneg_iff.mp (hH.diag_nonneg (i := 1))).1) (by norm_num)
  have hp := (Complex.nonneg_iff.mp (val_nonneg hH (1, phase (H 0 1)))).1
  rw [val_unit hH.1 (norm_phase h), mul_conj_phase, Complex.ofReal_re,
    Complex.neg_re, Complex.ofReal_re] at hp
  linarith

theorem hermitian_form_psd_of_effective {t : ℝ} {u : ℂ} (h : (block t u).PosSemidef) :
    ‖u‖ ≤ t ∧ 0 ≤ t ∧ (t = 0 → u = 0) := by
  have hb : ‖u‖ ≤ t := (offdiag_le_mass h).trans_eq (mass_block t u)
  exact ⟨hb, (norm_nonneg _).trans hb, fun ht =>
    norm_eq_zero.mp (le_antisymm (hb.trans_eq ht) (norm_nonneg _))⟩

section Sums
variable {ι : Type*} {s : Finset ι} {m : ι → ℝ} {H : ι → Form₂}

theorem effective_psd (hm : ∀ i ∈ s, 0 ≤ m i) (hH : ∀ i ∈ s, (H i).PosSemidef) :
    (∑ i ∈ s, m i • H i).PosSemidef :=
  Matrix.posSemidef_sum s fun i hi => (hH i hi).smul (hm i hi)

/-- Only the total restriction needs to have equal diagonals. -/
theorem effective_block_bound (hm : ∀ i ∈ s, 0 ≤ m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    {t : ℝ} {u : ℂ} (he : ∑ i ∈ s, m i • H i = block t u) :
    ‖u‖ ≤ t ∧ 0 ≤ t ∧ (t = 0 → u = 0) :=
  hermitian_form_psd_of_effective (he ▸ effective_psd hm hH)

theorem mass_sum (s : Finset ι) (m : ι → ℝ) (H : ι → Form₂) :
    mass (∑ i ∈ s, m i • H i) = ∑ i ∈ s, m i * mass (H i) := by
  simp only [mass, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intros
  ring

theorem wirtinger_sum (hm : ∀ i ∈ s, 0 ≤ m i) (hH : ∀ i ∈ s, (H i).PosSemidef) :
    ‖∑ i ∈ s, m i • H i 0 1‖ ≤ ∑ i ∈ s, m i * mass (H i) := by
  simpa only [Matrix.sum_apply, Matrix.smul_apply, mass_sum] using
    offdiag_le_mass (effective_psd hm hH)

/-- Paper E with arbitrary nonnegative scale and arbitrary unit phase. -/
theorem wirtinger_scaled (hm : ∀ i ∈ s, 0 ≤ m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {c : ℂ} (hu : ‖∑ i ∈ s, m i • H i 0 1‖ = ‖r • c‖) :
    r * ‖c‖ ≤ ∑ i ∈ s, m i * mass (H i) := by
  have h := wirtinger_sum hm hH
  rwa [hu, norm_smul, Real.norm_of_nonneg hr] at h

/-- Paper D in real coordinates. -/
theorem wirtinger_four_sheeted (hm : ∀ i ∈ s, 0 ≤ m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    (n : ℕ) (a b : ℝ)
    (hu : ‖∑ i ∈ s, m i • H i 0 1‖ = ‖((2 : ℝ) ^ (n-1)) • (⟨a,b⟩ : ℂ)‖) :
    2 ^ (n-1) * Real.sqrt (a^2 + b^2) ≤ ∑ i ∈ s, m i * mass (H i) := by
  simpa only [Complex.norm_def, Complex.normSq_apply, sq] using
    wirtinger_scaled hm hH (by positivity) hu

end Sums

/-! ## Degree normalizations -/

section Degree

/-- For the coefficient of θⁿ/n!, the pure Weil term drops out before
integration. This identity does not require dividing by the top degree. -/
theorem weil_degree_scale {n : ℕ} (W : WeilTypeDatum n) (B : WeilDiagonalBasis W)
    (t : ℚ) (b : W.E) (z : W.A.variety.rationalCohomology (2 * n))
    (hz : B.Represents t b z) :
    (WR_G2.thetaDegree W z : ℝ) = (t : ℝ) / n.factorial * (WR_G2.thetaTop W : ℝ) := by
  rw [WR_G2.weil_theta_degree W B t b z hz]
  push_cast
  rfl

/-- The undivided power has value n! on each positively oriented complex frame. -/
theorem wirtinger_degree_scale {m n : ℕ} (v : Fin (2*n) → Fin m → ℂ)
    (hv : CM_G2.realON v)
    (hp : (CM_G2.standard (Fin m)).Positive (CM_G2.toHerm (Fin m) ∘ v)) :
    (n.factorial : ℝ) * CM_G2.kahlerDivided (Fin m) n v = n.factorial := by
  rw [(CM_G2.wirtinger_calibration v hv).2.2.mpr hp, mul_one]

/-- With a common degree, calibrated volume is t times the top degree
divided by (n!)². The two models can have different ambient dimensions. -/
theorem weil_volume_scale {n N r j : ℕ} (W : WeilTypeDatum n) (B : WeilDiagonalBasis W)
    (t : ℚ) (b : W.E) (z : W.A.variety.rationalCohomology (2 * n))
    (hz : B.Represents t b z) {hd : CM_G2.Dim N r j n}
    {g : CM_G1a.Big N} {p : CM_G1a.Param N} (Z : CM_G2.EffectiveCycle hd g p)
    (hdeg : (Z.degree : ℚ) = WR_G2.thetaDegree W z) :
    Z.volume = (t : ℝ) * (WR_G2.thetaTop W : ℝ) / (n.factorial : ℝ) ^ 2 := by
  have he : (Z.degree : ℝ) = (WR_G2.thetaDegree W z : ℝ) := by exact_mod_cast hdeg
  rw [Z.volume_degree, he, weil_degree_scale W B t b z hz]
  ring

/-- In degree coordinates the bound is sharp with exactly the same equality
locus. Here t is the coefficient of θⁿ/n!, identified with the half-trace. -/
theorem weil_wirtinger_bound {n : ℕ} (W : WeilTypeDatum n) (B : WeilDiagonalBasis W)
    (t : ℚ) (b : W.E) (z : W.A.variety.rationalCohomology (2 * n))
    (hz : B.Represents t b z) (htop : 0 < WR_G2.thetaTop W)
    {H : Form₂} (hH : H.PosSemidef) (ht : mass H = (t : ℝ)) :
    let scale := (WR_G2.thetaTop W : ℝ) / (n.factorial : ℝ)
    ‖H 0 1‖ * scale ≤ (WR_G2.thetaDegree W z : ℝ) ∧
      ((WR_G2.thetaDegree W z : ℝ) = ‖H 0 1‖ * scale ↔ mass H = ‖H 0 1‖) := by
  intro scale
  have hs : 0 < scale := div_pos (by exact_mod_cast htop) (by positivity)
  have he : (WR_G2.thetaDegree W z : ℝ) = mass H * scale := by
    rw [weil_degree_scale W B t b z hz, ht]
    unfold scale
    ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (offdiag_le_mass hH) hs.le,
    mul_left_inj' hs.ne'⟩

end Degree

/-! ## Equality and rigidity -/

/-- Characterization valid even for a zero summand. -/
theorem unit_null_iff {H : Form₂} (hH : H.PosSemidef) {w : ℂ} (hw : ‖w‖ = 1) :
    val H (1,w) (1,w) = 0 ↔ mass H = ‖H 0 1‖ ∧ (H 0 1 = 0 ∨ w = phase (H 0 1)) := by
  rw [val_unit hH.1 hw, Complex.ofReal_eq_zero]
  constructor
  · intro he
    let z := H 0 1 * conj w
    have hz : ‖z‖ = ‖H 0 1‖ := by
      unfold z
      rw [norm_mul, Complex.norm_conj, hw, mul_one]
    have hre : z.re = -mass H := by change 2 * (mass H + z.re) = 0 at he; linarith
    have ht : mass H = ‖H 0 1‖ := by
      have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
      rw [hz, hre] at h
      exact le_antisymm (by linarith) (offdiag_le_mass hH)
    refine ⟨ht, or_iff_not_imp_left.mpr fun hu => ?_⟩
    have him : z.im = 0 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hre, ht, hz] at h
      nlinarith
    have heq : z = -(‖H 0 1‖ : ℂ) := by
      apply Complex.ext <;> simp [hre, ht, him]
    have hww : conj w * w = 1 := by
      rw [mul_comm, Complex.mul_conj', hw]; simp
    rw [phase, eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]
    have h := congrArg (· * w) heq
    change H 0 1 * conj w * w = _ at h
    rw [mul_assoc, hww, mul_one] at h
    linear_combination (norm := ring) h
  · rintro ⟨ht, hu | rfl⟩
    · simp [ht, hu]
    · rw [mul_conj_phase, Complex.neg_re, Complex.ofReal_re, ht]; ring

section Boundary
variable {ι : Type*} {s : Finset ι} {m : ι → ℝ} {H : ι → Form₂}

/-- No cancellation of nonnegative quadratic values at positive weights. -/
theorem sum_null_iff (hm : ∀ i ∈ s, 0 < m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    (v : ℂ × ℂ) :
    val (∑ i ∈ s, m i • H i) v v = 0 ↔ ∀ i ∈ s, val (H i) v v = 0 := by
  have he : val (∑ i ∈ s, m i • H i) v v = ∑ i ∈ s, m i • val (H i) v v := by
    simp only [val, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul]
  rw [he, Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => smul_nonneg (hm i hi).le (val_nonneg (hH i hi) v))]
  exact ⟨fun h i hi => (smul_eq_zero.mp (h i hi)).resolve_left (hm i hi).ne',
    fun h i hi => by rw [h i hi, smul_zero]⟩

/-- On a nonzero boundary ray the unique unit phase for all summands is
λ = -u/‖u‖. By `val_zero_iff`, every matrix kills the conjugated column. -/
theorem boundary_null_vector_iff (hm : ∀ i ∈ s, 0 < m i)
    (hH : ∀ i ∈ s, (H i).PosSemidef) (ht : 0 < mass (∑ i ∈ s, m i • H i)) :
    let S := ∑ i ∈ s, m i • H i
    let w := phase (S 0 1)
    mass S = ‖S 0 1‖ ↔ ‖w‖ = 1 ∧ (∀ i ∈ s, val (H i) (1,w) (1,w) = 0) ∧
      ∀ l : ℂ, ‖l‖ = 1 → (∀ i ∈ s, val (H i) (1,l) (1,l) = 0) → l = w := by
  intro S w
  have hS : S.PosSemidef := effective_psd (fun i hi => (hm i hi).le) hH
  constructor
  · intro he
    have hu : S 0 1 ≠ 0 := norm_pos_iff.mp (he ▸ (show 0 < mass S from ht))
    have hw : ‖w‖ = 1 := norm_phase hu
    refine ⟨hw, (sum_null_iff hm hH _).mp ((unit_null_iff hS hw).mpr ⟨he, Or.inr rfl⟩),
      fun l hl hn => ?_⟩
    exact ((unit_null_iff hS hl).mp ((sum_null_iff hm hH _).mpr hn)).2.resolve_left hu
  · rintro ⟨hw, h, _⟩
    exact ((unit_null_iff hS hw).mp ((sum_null_iff hm hH _).mpr h)).1

/-- The converse in terms of the phases of the entries, including total zero. -/
theorem boundary_of_aligned (hm : ∀ i ∈ s, 0 < m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    (ha : ∀ i ∈ s, mass (H i) = ‖H i 0 1‖ ∧ (H i 0 1 = 0 ∨
      H i 0 1 / (‖H i 0 1‖ : ℂ) =
        (∑ j ∈ s, m j • H j) 0 1 / (‖(∑ j ∈ s, m j • H j) 0 1‖ : ℂ))) :
    mass (∑ i ∈ s, m i • H i) = ‖(∑ i ∈ s, m i • H i) 0 1‖ := by
  let S := ∑ i ∈ s, m i • H i
  have hS : S.PosSemidef := effective_psd (fun i hi => (hm i hi).le) hH
  by_cases hu : S 0 1 = 0
  · rw [mass_sum, show (∑ i ∈ s, m i • H i) 0 1 = 0 from hu, norm_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨he, h⟩ := ha i hi
    have hz : H i 0 1 = 0 := by
      refine h.elim id fun he' => ?_
      change _ = S 0 1 / _ at he'
      rw [hu, zero_div] at he'
      by_contra hne
      exact div_ne_zero hne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)) he'
    rw [he, hz, norm_zero, mul_zero]
  have hw := norm_phase hu
  refine ((unit_null_iff hS hw).mp ((sum_null_iff hm hH _).mpr ?_)).1
  intro i hi
  obtain ⟨he, h⟩ := ha i hi
  refine (unit_null_iff (hH i hi) hw).mpr ⟨he, h.imp_right fun hi' => ?_⟩
  simp only [phase, neg_div]
  exact congrArg Neg.neg hi'.symm

/-- Equality forces each component to attain its own bound and all nonzero
off-diagonal entries to have the same direction. -/
theorem boundary_aligned_iff (hm : ∀ i ∈ s, 0 < m i) (hH : ∀ i ∈ s, (H i).PosSemidef)
    (ht : 0 < mass (∑ i ∈ s, m i • H i)) :
    let S := ∑ i ∈ s, m i • H i
    mass S = ‖S 0 1‖ ↔ ∀ i ∈ s, mass (H i) = ‖H i 0 1‖ ∧
      (H i 0 1 = 0 ∨ H i 0 1 / (‖H i 0 1‖ : ℂ) = S 0 1 / (‖S 0 1‖ : ℂ)) := by
  intro S
  refine ⟨fun he i hi => ?_, boundary_of_aligned hm hH⟩
  obtain ⟨hw, hv, _⟩ := (boundary_null_vector_iff hm hH ht).mp he
  obtain ⟨ht', h⟩ := (unit_null_iff (hH i hi) hw).mp (hv i hi)
  refine ⟨ht', h.imp_right fun hp => ?_⟩
  simpa only [phase, neg_div, neg_inj] using hp.symm

end Boundary

/-! ## Gram restrictions -/

section Gram
variable {κ : Type*} [Fintype κ]

/-- The columns are the conjugates of the evaluations on α and β. -/
def analysisMatrix (a b : κ → ℂ) : Matrix κ (Fin 2) ℂ :=
  Matrix.of (fun k => ![conj (a k), conj (b k)])

def gram (a b : κ → ℂ) : Form₂ := (analysisMatrix a b)ᴴ * analysisMatrix a b

theorem gram_psd (a b : κ → ℂ) : (gram a b).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype κ] in
lemma analysis_apply (a b : κ → ℂ) (x : ℂ × ℂ) (k : κ) :
    (analysisMatrix a b *ᵥ star (coords x)) k = conj (x.1 * a k + x.2 * b k) := by
  simp [analysisMatrix, coords, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem gram_val (a b : κ → ℂ) (x y : ℂ × ℂ) :
    val (gram a b) x y =
      ∑ k, (x.1 * a k + x.2 * b k) * conj (y.1 * a k + y.2 * b k) := by
  rw [val, gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
  simp [dotProduct, analysis_apply]

theorem gram_null_iff (a b : κ → ℂ) (w : ℂ) :
    val (gram a b) (1,w) (1,w) = 0 ↔ ∀ k, a k + w * b k = 0 := by
  rw [val, gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    dotProduct_star_self_eq_zero, funext_iff]
  simp only [analysis_apply, one_mul, Pi.zero_apply, map_eq_zero_iff _ (starRingEnd ℂ).injective]

/-- When a k = fₖ(α) and b k = fₖ(β), the restrictions satisfy
β = -λ⁻¹ α. Here λ is the null coordinate, and -λ⁻¹ is the multiplier. -/
theorem gram_restriction {a b : κ → ℂ} {w : ℂ} (hw : ‖w‖ = 1)
    (hv : val (gram a b) (1,w) (1,w) = 0) :
    ‖-w⁻¹‖ = 1 ∧ (∀ k, a k + w * b k = 0) ∧ b = (-w⁻¹) • a := by
  have h := (gram_null_iff a b w).mp hv
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  refine ⟨by rw [norm_neg, norm_inv, hw, inv_one], h, ?_⟩
  funext k
  change b k = -w⁻¹ * a k
  have he : a k = -(w * b k) := eq_neg_of_add_eq_zero_left (h k)
  rw [he, neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Gram

/-- Each component may have its own family of evaluation functionals.
All components acquire the same proportionality factor. -/
theorem boundary_gram_restriction {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {s : Finset ι} {m : ι → ℝ} (hm : ∀ i ∈ s, 0 < m i) (a b : ∀ i, κ i → ℂ) :
    let S := ∑ i ∈ s, m i • gram (a i) (b i)
    let w := phase (S 0 1)
    0 < mass S → mass S = ‖S 0 1‖ →
      ‖-w⁻¹‖ = 1 ∧ ∀ i ∈ s, (∀ k, a i k + w * b i k = 0) ∧ b i = (-w⁻¹) • a i := by
  intro S w ht he
  have hH (i : ι) (_ : i ∈ s) := gram_psd (a i) (b i)
  obtain ⟨hw, hv, _⟩ := (boundary_null_vector_iff hm hH ht).mp he
  exact ⟨by rw [norm_neg, norm_inv, show ‖w‖ = 1 from hw, inv_one],
    fun i hi => (gram_restriction hw (hv i hi)).2⟩

/-! ## Density for any complex subring with a non-real element -/

section Density
variable (O : Subring ℂ) (n : ℕ)

/-- Only the multiplicative ratios matter. Conjugation need not preserve O. -/
def phases : Set ℂ := {z | ∃ a ∈ O, a ≠ 0 ∧ z = (a / conj a) ^ n}

lemma phases_unit {z : ℂ} (h : z ∈ phases O n) : ‖z‖ = 1 := by
  obtain ⟨a, _, ha, rfl⟩ := h
  rw [norm_pow, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha), one_pow]

private lemma ratio_real_mul (x : ℝ) (hx : x ≠ 0) (a : ℂ) :
    (x : ℂ) * a / conj ((x : ℂ) * a) = a / conj a := by
  rw [map_mul, Complex.conj_ofReal, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx)]

/-- The affine chart ω + ℝ has no pole. Clearing one denominator realizes
each rational parameter by an element of the order. -/
private lemma affine_phases {ω : ℂ} (ho : ω ∈ O) (hi : ω.im ≠ 0) (x : ℝ) :
    ((ω + x) / conj (ω + x)) ^ n ∈ closure (phases O n) := by
  have hn (y : ℝ) : ω + y ≠ 0 := by
    intro he
    exact hi (by simpa using congrArg Complex.im he)
  let f : ℝ → ℂ := fun y => ((ω + y) / conj (ω + y)) ^ n
  have hf : Continuous f := by
    unfold f
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun y => by intro he; apply hn y; simpa using congrArg (starRingEnd ℂ) he)).pow _
  change f x ∈ _
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).induction_on x
    (p := fun y => f y ∈ closure (phases O n)) (isClosed_closure.preimage hf)
  intro q
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hc : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply subset_closure
  refine ⟨((q.den : ℝ) : ℂ) * (ω + ((q : ℝ) : ℂ)), ?_,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) (hn _), ?_⟩
  · rw [Complex.ofReal_natCast, Complex.ofReal_ratCast, Rat.cast_def, mul_add,
      mul_div_cancel₀ _ hc]
    exact O.add_mem (O.mul_mem (natCast_mem O _) ho) (intCast_mem O _)
  · rw [ratio_real_mul _ hq]

/-- Equality of closures in ℂ, including the omitted point of the affine
chart. A (2n)-th root of a unit z supplies a direction a with (a/conj a)^n = z. -/
theorem effective_cone_boundary_density {ω : ℂ} (ho : ω ∈ O) (hi : ω.im ≠ 0)
    (hn : 1 ≤ n) : closure (phases O n) = {z : ℂ | ‖z‖ = 1} := by
  refine Set.Subset.antisymm (closure_minimal (fun _ h => phases_unit O n h)
    (isClosed_eq continuous_norm continuous_const)) ?_
  intro z hz
  change ‖z‖ = 1 at hz
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 * n by omega)
  have hu : ‖a‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show 2 * n ≠ 0 by omega)).mp
    rw [← norm_pow, ha, hz, one_pow]
  have h1 : a * conj a = 1 := by rw [Complex.mul_conj', hu]; simp
  have hc : conj a ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have he : a / conj a = a ^ 2 := by
    rw [div_eq_iff hc, sq, mul_assoc, h1, mul_one]
  rw [← ha, pow_mul, ← he]
  by_cases h : a.im = 0
  · have hr : conj a = a := Complex.conj_eq_iff_im.mpr h
    have hne : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
    rw [hr, div_self hne, one_pow]
    exact subset_closure ⟨1, O.one_mem, one_ne_zero, by simp⟩
  let r := a.im / ω.im
  have hr : r ≠ 0 := div_ne_zero h hi
  let x := a.re / r - ω.re
  have heq : a = (r : ℂ) * (ω + x) := by
    apply Complex.ext
    · simp [Complex.mul_re, x, mul_div_cancel₀ _ hr]
    · simp [Complex.mul_im, r, div_mul_cancel₀ _ hi]
  rw [heq, ratio_real_mul _ hr]
  exact affine_phases O n ho hi x

end Density

/-! ## The closed convex cone -/

section Cone

/-- The pointed hull includes zero, and closure is in the real product space. -/
def orbitCone (O : Subring ℂ) (n : ℕ) (t : ℝ) (u : ℂ) : PointedCone ℝ (ℝ × ℂ) :=
  (PointedCone.hull ℝ ((fun z : ℂ => (t, z * u)) '' phases O n)).closure

private lemma orbitCone_le (O : Subring ℂ) (n : ℕ) {s t : ℝ} {u : ℂ}
    (hs : 0 < s) (ht : t = s * ‖u‖) :
    (orbitCone O n t u : Set (ℝ × ℂ)) ⊆ {p | s * ‖p.2‖ ≤ p.1} := by
  rw [orbitCone, PointedCone.coe_closure]
  refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_fst)
  intro p hp
  obtain ⟨c, hc, hn, rfl⟩ := PointedCone.mem_hull_set.mp hp
  change s * ‖(∑ x ∈ c.support, c x • x).2‖ ≤ (∑ x ∈ c.support, c x • x).1
  rw [Prod.snd_sum, Prod.fst_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs.le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hc hx
  change s * ‖c (t, z * u) • (z * u)‖ ≤ c (t, z * u) * t
  rw [norm_smul, Real.norm_of_nonneg (hn _), norm_mul, phases_unit O n hz, one_mul,
    mul_left_comm, ← ht]

/-- Once all rotations of one nonzero boundary point are present, a general
point is a boundary point plus a nonnegative multiple of the central ray. -/
private lemma sector_subset (C : PointedCone ℝ (ℝ × ℂ)) {s t : ℝ} {u : ℂ}
    (hs : 0 < s) (ht : t = s * ‖u‖) (ht0 : 0 < t)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → (t, z * u) ∈ C) :
    {p : ℝ × ℂ | s * ‖p.2‖ ≤ p.1} ⊆ (C : Set (ℝ × ℂ)) := by
  have hu : 0 < ‖u‖ := pos_of_mul_pos_right (ht ▸ ht0 : 0 < s * ‖u‖) hs.le
  have axis : (2 * t, (0 : ℂ)) ∈ C := by
    simpa [two_mul] using C.add_mem (hC 1 (by simp)) (hC (-1) (by simp))
  rintro ⟨d, c⟩ (h : s * ‖c‖ ≤ d)
  have center : (d - s * ‖c‖, (0 : ℂ)) ∈ C := by
    have hp : 0 < 2 * t := by positivity
    have h' := PointedCone.smul_mem C (div_nonneg (sub_nonneg.mpr h) hp.le) axis
    simpa [Prod.smul_mk, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] using h'
  have edge : (s * ‖c‖, c) ∈ C := by
    by_cases hc : c = 0
    · rw [hc, norm_zero, mul_zero]; exact C.zero_mem
    let r := ‖c‖ / ‖u‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hc) hu
    have hru : ‖r • u‖ = ‖c‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, show r = ‖c‖ / ‖u‖ from rfl, div_mul_cancel₀ _ hu.ne']
    have hne : r • u ≠ 0 := norm_ne_zero_iff.mp (by rw [hru]; exact norm_ne_zero_iff.mpr hc)
    have hz : ‖c / (r • u)‖ = 1 := by
      rw [norm_div, hru, div_self (norm_ne_zero_iff.mpr hc)]
    have he : r • (t, c / (r • u) * u) = (s * ‖c‖, c) := by
      apply Prod.ext
      · change r * t = _
        rw [ht, mul_left_comm, show r = ‖c‖ / ‖u‖ from rfl, div_mul_cancel₀ _ hu.ne']
      · change r • (c / (r • u) * u) = c
        rw [← mul_smul_comm, div_mul_cancel₀ _ hne]
    rw [← he]
    exact PointedCone.smul_mem C hr.le (hC _ hz)
  simpa using C.add_mem center edge

/-- The closed convex cone generated by the order orbit is the full norm cone. -/
theorem effective_cone_eq (O : Subring ℂ) (n : ℕ) {ω : ℂ} (ho : ω ∈ O)
    (hi : ω.im ≠ 0) (hn : 1 ≤ n) {s t : ℝ} {u : ℂ} (hs : 0 < s)
    (ht : t = s * ‖u‖) (ht0 : 0 < t) :
    (orbitCone O n t u : Set (ℝ × ℂ)) = {p | s * ‖p.2‖ ≤ p.1} := by
  refine Set.Subset.antisymm (orbitCone_le O n hs ht) (sector_subset _ hs ht ht0 ?_)
  intro z hz
  have hm : z ∈ closure (phases O n) := by
    rw [effective_cone_boundary_density O n ho hi hn]
    exact hz
  have hf : Continuous (fun w : ℂ => (t, w * u)) := by fun_prop
  exact closure_mono (PointedCone.subset_hull (R := ℝ))
    (hf.continuousWithinAt.mem_closure_image hm)

end Cone

/-! ## Positive integral sums and detection -/

section Minima
variable {X A : Type*} [AddCommMonoid A] (Z : X → A) (deg : X → ℕ) (P : A → Prop)

/-- The index type lists the admissible irreducible components. -/
def irreducibleDegrees : Set ℕ := {d | ∃ i, P (Z i) ∧ d = deg i}

/-- Degree is extended additively from the components. -/
def effectiveDegrees : Set ℕ := {d | ∃ (s : Finset X) (m : X → ℕ),
    (∀ i ∈ s, 0 < m i) ∧ P (∑ i ∈ s, m i • Z i) ∧ d = ∑ i ∈ s, m i * deg i}

def ComponentDetected : Prop :=
  ∀ (s : Finset X) (m : X → ℕ), (∀ i ∈ s, 0 < m i) →
    P (∑ i ∈ s, m i • Z i) → ∃ i ∈ s, P (Z i)

theorem additive_degree (D : A →+ ℕ) (s : Finset X) (m : X → ℕ) :
    D (∑ i ∈ s, m i • Z i) = ∑ i ∈ s, m i * D (Z i) := by
  simp only [map_sum, map_nsmul, smul_eq_mul]

theorem detecting_component (hd : ComponentDetected Z P) {s : Finset X} {m : X → ℕ}
    (hm : ∀ i ∈ s, 0 < m i) (hp : P (∑ i ∈ s, m i • Z i)) :
    ∃ i ∈ s, P (Z i) ∧ deg i ≤ ∑ j ∈ s, m j * deg j := by
  obtain ⟨i, hi, h⟩ := hd s m hm hp
  exact ⟨i, hi, h, (Nat.le_mul_of_pos_left _ (hm i hi)).trans
    (Finset.single_le_sum (f := fun j => m j * deg j) (fun _ _ => Nat.zero_le _) hi)⟩

/-- The empty case has value ⊤ on both sides. Zero-degree components are allowed. -/
theorem effective_minimum (hd : ComponentDetected Z P) :
    CM_G6.minimum (effectiveDegrees Z deg P) = CM_G6.minimum (irreducibleDegrees Z deg P) := by
  have hs : irreducibleDegrees Z deg P ⊆ effectiveDegrees Z deg P := by
    rintro _ ⟨i, hp, rfl⟩
    exact ⟨{i}, fun _ => 1, by simp, by simpa using hp, by simp⟩
  by_cases h : (effectiveDegrees Z deg P).Nonempty
  · obtain ⟨s, m, hm, hp, he⟩ := Nat.sInf_mem h
    obtain ⟨i, _, hi, hl⟩ := detecting_component Z deg P hd hm hp
    have hmem : deg i ∈ irreducibleDegrees Z deg P := ⟨i, hi, rfl⟩
    have h' : (irreducibleDegrees Z deg P).Nonempty := ⟨_, hmem⟩
    simp only [CM_G6.minimum, h, h', ite_true]
    exact congrArg (fun x : ℕ => (x : WithTop ℕ)) (le_antisymm
      (Nat.sInf_le (hs (Nat.sInf_mem h'))) ((Nat.sInf_le hmem).trans (hl.trans_eq he.symm)))
  · have h' : ¬(irreducibleDegrees Z deg P).Nonempty := fun ne => h (ne.mono hs)
    simp only [CM_G6.minimum, h, h', ite_false]

/-- Under strict positivity a minimum witness consists of one reduced component.
Only degrees on the support of that witness need be strictly positive. -/
theorem effective_minimal_irreducible (hd : ComponentDetected Z P) :
    CM_G6.minimum (effectiveDegrees Z deg P) = CM_G6.minimum (irreducibleDegrees Z deg P) ∧
    ∀ (s : Finset X) (m : X → ℕ), (∀ i ∈ s, 0 < m i) → P (∑ i ∈ s, m i • Z i) →
      (∀ i ∈ s, 0 < deg i) →
      CM_G6.minimum (effectiveDegrees Z deg P) = ↑(∑ i ∈ s, m i * deg i) →
      s.card = 1 ∧ ∀ i ∈ s, m i = 1 := by
  refine ⟨effective_minimum Z deg P hd, ?_⟩
  intro s m hm hp hpos hmin
  obtain ⟨i, hi, hiP⟩ := hd s m hm hp
  have hmem : deg i ∈ irreducibleDegrees Z deg P := ⟨i, hiP, rfl⟩
  rw [effective_minimum Z deg P hd, CM_G6.minimum, ite_eq_left ⟨_, hmem⟩] at hmin
  have hle : ∑ j ∈ s, m j * deg j ≤ deg i := by
    have he : sInf (irreducibleDegrees Z deg P) = ∑ j ∈ s, m j * deg j :=
      WithTop.coe_eq_coe.mp hmin
    exact he.symm.le.trans (Nat.sInf_le hmem)
  rw [← Finset.sum_erase_add _ _ hi] at hle
  have hmi := Nat.le_mul_of_pos_left (deg i) (hm i hi)
  have hs : s = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra hn
    have hlt := Finset.single_le_sum (f := fun k => m k * deg k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hn, hj⟩)
    have hgt := Nat.mul_pos (hm j hj) (hpos j hj)
    omega
  have hone : m i = 1 := by
    apply le_antisymm _ (hm i hi)
    apply le_of_mul_le_mul_right _ (hpos i hi)
    rw [one_mul]
    omega
  simp [hs, hone]

end Minima

end Proofs.Shared.SH_G1
