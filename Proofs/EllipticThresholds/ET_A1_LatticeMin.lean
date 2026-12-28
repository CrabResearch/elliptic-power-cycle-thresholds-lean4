import Proofs.Shared.SH_G1_WirtingerWeil
import Proofs.Shared.SH_G4_GeneralWeilAndElliptic
import Mathlib.Data.Nat.Squarefree
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Paper G, Theorem 1.1 in the integral Hermitian lattice

We use the coordinates of `SH_G4`. The diagonal has off-diagonal entry 1.
The minimum concerns lattice points in the closed nef cone. Realization by
effective divisors is a separate geometric step.
-/

namespace Proofs.EllipticThresholds.ET_A1

open Proofs.Shared.SH_G4
open QuadraticAlgebra (norm trace)

variable {O : ImaginaryOrder}

/-- New nef classes in the basis 1, ω of the endomorphism order. -/
def newClasses (O : ImaginaryOrder) : Set (H2 O) :=
  {M | M.2.2.im ≠ 0 ∧ 0 ≤ M.1 ∧ 0 ≤ M.2.1 ∧ norm M.2.2 ≤ M.1 * M.2.1}

/-- The closed cone, including its vertex and both coordinate rays. -/
theorem nef_boundary_iff (M : H2 O) :
    (0 ≤ M.1 ∧ 0 ≤ M.2.1 ∧ norm M.2.2 ≤ M.1 * M.2.1) ↔
      0 ≤ inter O M M ∧ 0 ≤ degH M := by
  rw [inter_self, degH_eq]
  constructor
  · rintro ⟨ha, hb, hn⟩
    omega
  · rintro ⟨hs, hd⟩
    have hn : norm M.2.2 ≤ M.1 * M.2.1 := by omega
    rcases mul_nonneg_iff.mp ((norm_nonneg M.2.2).trans hn) with h | h <;> omega

/-- The inner ceiling, evaluated entirely in natural numbers. -/
def minNorm (D : ℕ) : ℕ := (D + 3) / 4

/-- The least natural number whose square is at least four times the least norm. -/
def threshold (D : ℕ) : ℕ :=
  if 4 * minNorm D = 0 then 0 else Nat.sqrt (4 * minNorm D - 1) + 1

theorem threshold_le_iff (D l : ℕ) : threshold D ≤ l ↔ 4 * minNorm D ≤ l ^ 2 := by
  unfold threshold
  split
  · omega
  · rw [Nat.succ_le_iff, Nat.sqrt_lt, sq]
    omega

theorem minNorm_eq_ceil (D : ℕ) : minNorm D = ⌈(D : ℝ) / 4⌉₊ := by
  have h (n : ℕ) : ⌈(D : ℝ) / 4⌉₊ ≤ n ↔ minNorm D ≤ n := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have e : (D : ℝ) ≤ (n : ℝ) * 4 ↔ D ≤ n * 4 := by norm_cast
    rw [e, minNorm]
    omega
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem threshold_eq_ceil (D : ℕ) :
    threshold D = ⌈2 * Real.sqrt ↑⌈(D : ℝ) / 4⌉₊⌉₊ := by
  rw [← minNorm_eq_ceil]
  have h (l : ℕ) : ⌈2 * Real.sqrt (minNorm D)⌉₊ ≤ l ↔ threshold D ≤ l := by
    rw [Nat.ceil_le, threshold_le_iff, ← sq_le_sq₀ (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    norm_cast
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem disc_abs (O : ImaginaryOrder) : (O.disc.natAbs : ℤ) = -O.disc := by
  rw [Int.natCast_natAbs, abs_of_neg (show O.disc < 0 from O.negative)]

/-- Normalizing the trace works even for a negative starting trace. -/
def generator (O : ImaginaryOrder) : O.R := ⟨-(O.t / 2), 1⟩

@[simp] theorem generator_im (O : ImaginaryOrder) : (generator O).im = 1 := rfl

theorem generator_trace (O : ImaginaryOrder) : trace (generator O) = O.t % 2 := by
  rw [QuadraticAlgebra.trace_def]
  simp only [generator, mul_one]
  omega

theorem generator_norm (O : ImaginaryOrder) :
    norm (generator O) = (minNorm O.disc.natAbs : ℤ) := by
  have h := trace_norm_discriminant (generator O)
  rw [generator_trace, generator_im, one_pow, one_mul] at h
  have hd := disc_abs O
  unfold minNorm
  rcases (show O.t % 2 = 0 ∨ O.t % 2 = 1 by omega) with ht | ht <;>
    rw [ht] at h <;> norm_num at h <;> omega

theorem minNorm_le {β : O.R} (hβ : β.im ≠ 0) :
    (minNorm O.disc.natAbs : ℤ) ≤ norm β := by
  have hv : 1 ≤ β.im ^ 2 := by
    have : 0 < β.im ^ 2 := sq_pos_of_ne_zero hβ
    omega
  have hd : O.disc < 0 := O.negative
  have h := mul_le_mul_of_nonpos_right hv hd.le
  rw [← trace_norm_discriminant, one_mul] at h
  have ht := sq_nonneg (trace β)
  have ha := disc_abs O
  unfold minNorm
  omega

/-- The two possible discriminant residues yield the trace-zero and trace-one
generators, respectively. -/
theorem generator_cases (O : ImaginaryOrder) :
    (trace (generator O) = 0 ∧ O.disc = -4 * (minNorm O.disc.natAbs : ℤ)) ∨
    (trace (generator O) = 1 ∧ O.disc = 1 - 4 * (minNorm O.disc.natAbs : ℤ)) := by
  have h := trace_norm_discriminant (generator O)
  rw [generator_im, one_pow, one_mul, generator_norm, generator_trace] at h
  rw [generator_trace]
  rcases (show O.t % 2 = 0 ∨ O.t % 2 = 1 by omega) with ht | ht <;>
    rw [ht] at h ⊢ <;> norm_num at h ⊢ <;> omega

theorem least_noninteger_norm (O : ImaginaryOrder) :
    IsLeast {N : ℤ | ∃ β : O.R, β.im ≠ 0 ∧ norm β = N} (↑(minNorm O.disc.natAbs) : ℤ) := by
  refine ⟨⟨generator O, one_ne_zero, generator_norm O⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact minNorm_le hβ

/-- Rational coordinates for the Hermitian lattice in the basis 1, ω. -/
def rationalCoords (M : H2 O) : ℚ × ℚ × ℚ × ℚ :=
  (M.1, M.2.1, M.2.2.re, M.2.2.im)

/-- The span in the definition of newness in Section 1. -/
def oldSpan (O : ImaginaryOrder) : Submodule ℚ (ℚ × ℚ × ℚ × ℚ) :=
  Submodule.span ℚ {rationalCoords (axis₁ O), rationalCoords (axis₂ O),
    rationalCoords (diagonal O)}

theorem mem_oldSpan_iff (M : H2 O) :
    rationalCoords M ∈ oldSpan O ↔ M.2.2.im = 0 := by
  have hz : rationalCoords (axis₁ O) = (0, 1, 0, 0) := by
    simp [rationalCoords, axis₁]
  have hw : rationalCoords (axis₂ O) = (1, 0, 0, 0) := by
    simp [rationalCoords, axis₂]
  have hd : rationalCoords (diagonal O) = (1, 1, 1, 0) := by
    simp [rationalCoords, diagonal, show (1 : O.R).re = 1 from rfl,
      show (1 : O.R).im = 0 from rfl]
  simp only [oldSpan, hz, hw, hd, Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, he⟩
    simpa [rationalCoords] using congrArg (fun v => v.2.2.2) he
  · intro h
    refine ⟨↑M.2.1 - (M.2.2.re : ℚ), _, ⟨↑M.1 - (M.2.2.re : ℚ), _,
      ⟨(M.2.2.re : ℚ), rfl⟩, rfl⟩, ?_⟩
    simp [rationalCoords, h]

/-- In fact the three old classes already span all integral points of this hyperplane. -/
theorem mem_integral_span_iff (M : H2 O) :
    M ∈ Submodule.span ℤ {axis₁ O, axis₂ O, diagonal O} ↔ M.2.2.im = 0 := by
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
    simp [axis₁, axis₂, diagonal]
  · intro h
    refine ⟨M.2.1 - M.2.2.re, _, ⟨M.1 - M.2.2.re, _, ⟨M.2.2.re, rfl⟩, rfl⟩, ?_⟩
    ext <;> simp [axis₁, axis₂, diagonal, h]

theorem mem_newClasses_iff (M : H2 O) :
    M ∈ newClasses O ↔ rationalCoords M ∉ oldSpan O ∧ 0 ≤ inter O M M ∧ 0 ≤ degH M := by
  rw [mem_oldSpan_iff, ← nef_boundary_iff]
  rfl

/-- The balanced split of a proposed degree, in the original order basis. -/
def balanced (O : ImaginaryOrder) (l : ℕ) : H2 O :=
  (↑(l / 2), ↑((l + 1) / 2), generator O)

theorem balanced_degree (O : ImaginaryOrder) (l : ℕ) :
    degH (balanced O l) = (l : ℤ) := by
  rw [degH_eq]
  unfold balanced
  dsimp
  omega

theorem balanced_mem (O : ImaginaryOrder) (l : ℕ) (hl : threshold O.disc.natAbs ≤ l) :
    balanced O l ∈ newClasses O := by
  refine ⟨one_ne_zero, Int.natCast_nonneg _, Int.natCast_nonneg _, ?_⟩
  change norm (generator O) ≤ (↑(l / 2) : ℤ) * ↑((l + 1) / 2)
  rw [generator_norm]
  have h := (threshold_le_iff _ _).mp hl
  have hs : 4 * (minNorm O.disc.natAbs : ℤ) ≤ (l : ℤ) ^ 2 := by exact_mod_cast h
  have hsum : (↑(l / 2) : ℤ) + ↑((l + 1) / 2) = l := by omega
  have hdiff : (↑((l + 1) / 2) : ℤ) - ↑(l / 2) = 0 ∨
      (↑((l + 1) / 2) : ℤ) - ↑(l / 2) = 1 := by omega
  rw [← hsum] at hs
  have hd : ((↑((l + 1) / 2) : ℤ) - ↑(l / 2)) ^ 2 ≤ 1 := by
    rcases hdiff with he | he <;> rw [he] <;> norm_num
  nlinarith only [hd, hs]

theorem degree_lower_bound {M : H2 O} (hM : M ∈ newClasses O) :
    (threshold O.disc.natAbs : ℤ) ≤ degH M := by
  obtain ⟨hβ, ha, hb, hn⟩ := hM
  rw [degH_eq]
  have h : 4 * (minNorm O.disc.natAbs : ℤ) ≤ (M.1 + M.2.1) ^ 2 := by
    nlinarith only [(minNorm_le hβ).trans hn, sq_nonneg (M.1 - M.2.1)]
  have ht : threshold O.disc.natAbs ≤ (M.1 + M.2.1).toNat := by
    rw [threshold_le_iff]
    zify
    rwa [Int.toNat_of_nonneg (add_nonneg ha hb)]
  omega

/-- Every integer degree from the threshold onwards is attained. -/
theorem degree_attainable_iff (O : ImaginaryOrder) (l : ℕ) :
    (∃ M ∈ newClasses O, degH M = (l : ℤ)) ↔ 4 * minNorm O.disc.natAbs ≤ l ^ 2 := by
  rw [← threshold_le_iff]
  constructor
  · rintro ⟨M, hM, he⟩
    have := degree_lower_bound hM
    omega
  · exact fun hl => ⟨_, balanced_mem O l hl, balanced_degree O l⟩

/-- Pure natural-number version of the lattice minimum. -/
theorem lattice_min_nat (O : ImaginaryOrder) :
    IsLeast {l : ℕ | ∃ M ∈ newClasses O, degH M = (l : ℤ)} (threshold O.disc.natAbs) := by
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq, degree_attainable_iff, ← threshold_le_iff]
  exact ⟨le_rfl, fun _ h => h⟩

theorem lattice_min_degree (O : ImaginaryOrder) :
    IsLeast (degH '' newClasses O) (threshold O.disc.natAbs : ℤ) := by
  refine ⟨⟨_, balanced_mem O _ le_rfl, balanced_degree O _⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact degree_lower_bound hM

/-- Theorem 1.1, in the integral Hermitian model with the paper's two ceilings. -/
theorem theorem_1_1_lattice_min (O : ImaginaryOrder) :
    IsLeast ((fun M : H2 O => M.1 + M.2.1) '' newClasses O)
      (↑⌈2 * Real.sqrt ↑⌈(O.disc.natAbs : ℝ) / 4⌉₊⌉₊ : ℤ) := by
  rw [← threshold_eq_ceil, ← show (degH : H2 O → ℤ) = fun M => M.1 + M.2.1 from
    funext degH_eq]
  exact lattice_min_degree O

/-! ## Primitivity and rank-one classes -/

/-- Integral primitivity, allowing either sign for a generator of the same line. -/
def Primitive (M : H2 O) : Prop := ∀ (n : ℕ) (L : H2 O), n • L = M → n = 1

theorem threshold_pos (O : ImaginaryOrder) : 0 < threshold O.disc.natAbs := by
  have hd : O.disc < 0 := O.negative
  have h := disc_abs O
  rw [← not_le, threshold_le_iff, minNorm]
  norm_num
  omega

theorem degH_nsmul (n : ℕ) (M : H2 O) : degH (n • M) = (n : ℤ) * degH M := by
  rw [degH, ← Nat.cast_smul_eq_nsmul ℤ, map_smul, smul_eq_mul]
  rfl

theorem inter_self_nsmul (n : ℕ) (M : H2 O) :
    inter O (n • M) (n • M) = (n : ℤ) ^ 2 * inter O M M := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, sq, mul_assoc]

/-- Away from the vertex, integral points on the isotropic boundary are
positive integral multiples of primitive points on the same boundary. -/
theorem primitive_boundary_iff (M : H2 O) :
    (inter O M M = 0 ∧ 0 < degH M) ↔
    ∃ (B : H2 O) (n : ℕ), Primitive B ∧ inter O B B = 0 ∧ 0 < degH B ∧
      0 < n ∧ n • B = M := by
  constructor
  · rintro ⟨hz, hd⟩
    generalize he : (degH M).toNat = d
    induction d using Nat.strong_induction_on generalizing M with
    | h d ih =>
      by_cases hp : Primitive M
      · exact ⟨M, 1, hp, hz, hd, by decide, one_smul _ _⟩
      unfold Primitive at hp
      push Not at hp
      obtain ⟨m, L, rfl, hm⟩ := hp
      rw [degH_nsmul] at hd he
      rw [inter_self_nsmul] at hz
      have hL := pos_of_mul_pos_right hd (Int.natCast_nonneg m)
      have hm' := pos_of_mul_pos_left hd hL.le
      have hLz := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hm'.ne')
      have hlt : degH L < (m : ℤ) * degH L := by
        exact lt_mul_of_one_lt_left hL (by omega)
      obtain ⟨B, n, hB, hzB, hdB, hn, hnB⟩ :=
        ih (degH L).toNat (by omega) L hLz hL rfl
      exact ⟨B, m * n, hB, hzB, hdB, Nat.mul_pos (by omega) hn, by rw [mul_smul, hnB]⟩
  · rintro ⟨B, n, _, hz, hd, hn, rfl⟩
    rw [inter_self_nsmul, hz, mul_zero, degH_nsmul]
    exact ⟨rfl, mul_pos (by exact_mod_cast hn) hd⟩

/-- Dividing a new class by any positive integral content preserves newness and nefness. -/
theorem new_of_smul {n : ℕ} {L : H2 O} (h : n • L ∈ newClasses O) :
    0 < n ∧ L ∈ newClasses O := by
  have hn : 0 < n := by
    by_contra! he
    have hz : n = 0 := by omega
    simp [hz, newClasses] at h
  obtain ⟨hβ, hnef⟩ := h
  obtain ⟨hi, hd⟩ := (nef_boundary_iff _).mp hnef
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  rw [inter_self_nsmul] at hi
  rw [degH_nsmul] at hd
  refine ⟨hn, ?_, (nef_boundary_iff L).mpr ⟨?_, ?_⟩⟩
  · intro he
    apply hβ
    simp [he]
  · exact nonneg_of_mul_nonneg_right hi (pow_pos hp 2)
  · exact nonneg_of_mul_nonneg_right hd hp

/-- Every minimum point is primitive, including when the determinant vanishes. -/
theorem minimal_primitive {M : H2 O} (hM : M ∈ newClasses O)
    (hdeg : degH M = (threshold O.disc.natAbs : ℤ)) : Primitive M := by
  rintro n L rfl
  obtain ⟨hn, hL⟩ := new_of_smul hM
  have hl := degree_lower_bound hL
  have hp : (0 : ℤ) < threshold O.disc.natAbs := by exact_mod_cast threshold_pos O
  rw [degH_nsmul] at hdeg
  have he : (n : ℤ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hp.trans_le hl)
    rw [one_mul, hdeg]
    exact hl
  omega

/-- In SH_G4 coordinates the off-diagonal entry of a row is minus the
conjugate of the usual entry (star u) * v. -/
def rowClass (u v : O.R) : H2 O := (norm u, norm v, -(u * star v))

theorem rowClass_graph (φ : O.R) : rowClass φ (-1) = graph φ := by
  simp [rowClass, graph, QuadraticAlgebra.norm_neg]

/-- The zero determinant identity in the row convention, with no division by a. -/
theorem boundary_row (M : H2 O) (h : inter O M M = 0) :
    M.1 • M = rowClass (M.1 : O.R) (-star M.2.2) := by
  rw [inter_self] at h
  have he : M.1 * M.2.1 = norm M.2.2 := by omega
  apply Prod.ext
  · simp [rowClass, QuadraticAlgebra.norm_intCast, sq]
  apply Prod.ext
  · simp [rowClass, he, QuadraticAlgebra.norm_star]
  · simp [rowClass, zsmul_eq_mul]

/-- The normalized balanced matrix gives an explicit primitive witness. -/
theorem minimum_witness (O : ImaginaryOrder) :
    let W := balanced O (threshold O.disc.natAbs)
    W ∈ newClasses O ∧ degH W = (threshold O.disc.natAbs : ℤ) ∧
      Primitive W ∧ W.2.2.im = 1 ∧ W.1 ≤ W.2.1 ∧ W.2.1 ≤ W.1 + 1 := by
  intro W
  have hm : W ∈ newClasses O := balanced_mem O _ le_rfl
  have hd : degH W = _ := balanced_degree O _
  refine ⟨hm, hd, minimal_primitive hm hd, rfl, ?_⟩
  dsimp [W, balanced]
  omega

section Components

open Proofs.Shared.SH_G1

variable {ι : Type*}

/-- A sum of old classes is old, even with multiplicities. -/
theorem new_component (Z : ι → H2 O) :
    ComponentDetected Z (fun M => M.2.2.im ≠ 0) := by
  intro s m _ h
  by_contra! hall
  apply h
  rw [← mem_integral_span_iff]
  apply Submodule.sum_mem
  intro i hi
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  exact Submodule.smul_mem _ _ ((mem_integral_span_iff _).mpr (hall i hi))

/-- Section 3's last minimality argument. In any decomposition into nef classes
of strictly positive degree, a new minimizer has one component, taken once. -/
theorem minimal_decomposition (Z : ι → H2 O) (s : Finset ι) (m : ι → ℕ)
    (hZ : ∀ i, 0 ≤ inter O (Z i) (Z i) ∧ 0 < degH (Z i))
    (hm : ∀ i ∈ s, 0 < m i) (hnew : (∑ i ∈ s, m i • Z i).2.2.im ≠ 0)
    (hdeg : degH (∑ i ∈ s, m i • Z i) = (threshold O.disc.natAbs : ℤ)) :
    s.card = 1 ∧ ∀ i ∈ s, m i = 1 := by
  let d (i : ι) := (degH (Z i)).toNat
  let P := fun M : H2 O => M.2.2.im ≠ 0
  have hd : ∑ i ∈ s, m i * d i = threshold O.disc.natAbs := by
    apply Nat.cast_injective (R := ℤ)
    rw [← hdeg, degH, map_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul, show (d i : ℤ) = degH (Z i) from Int.toNat_of_nonneg (hZ i).2.le]
    exact (degH_nsmul _ _).symm
  have hmem : ∑ i ∈ s, m i * d i ∈ effectiveDegrees Z d P := ⟨s, m, hm, hnew, rfl⟩
  refine (effective_minimal_irreducible Z d P (new_component Z)).2 s m hm hnew
    (fun i _ => by have := (hZ i).2; unfold d; omega) ?_
  rw [Proofs.CMDegrees.CM_G6.minimum, ite_eq_left ⟨_, hmem⟩]
  apply congrArg (fun a : ℕ => (a : WithTop ℕ))
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨t, k, hk, ht, he⟩ := Nat.sInf_mem (show (effectiveDegrees Z d P).Nonempty from ⟨_, hmem⟩)
  obtain ⟨i, _, hi, hle⟩ := detecting_component Z d P (new_component Z) hk ht
  have hl := degree_lower_bound (M := Z i)
    ⟨hi, (nef_boundary_iff _).mpr ⟨(hZ i).1, (hZ i).2.le⟩⟩
  rw [hd, he]
  exact le_trans (show threshold O.disc.natAbs ≤ d i by unfold d; omega) hle

end Components

/-! ## The opening curve and its reductions -/

/-- The short Weierstrass equation y² = x³ - x + 1. -/
def openingCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 1⟩

theorem openingCurve_disc : openingCurve.Δ = -368 := by
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, openingCurve]

instance : openingCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, openingCurve_disc, isUnit_iff_ne_zero]
  norm_num

theorem openingCurve_j : openingCurve.j = -6912 / 23 := by
  rw [WeierstrassCurve.j_eq, openingCurve_disc]
  norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, openingCurve]

/-- One point at infinity, plus the solutions y² + x ≡ x³ + 1 mod p.
Moving x to the left avoids truncated subtraction in ℕ. -/
def pointCount (p : ℕ) : ℕ :=
  1 + ((List.range p).map fun x =>
    ((List.range p).filter fun y => (y * y + x) % p == (x * x * x + 1) % p).length).sum

theorem pointCount_29 : pointCount 29 = 37 := by decide +kernel
theorem pointCount_31 : pointCount 31 = 35 := by decide +kernel
theorem pointCount_41 : pointCount 41 = 51 := by decide +kernel

theorem squarefree_table : Squarefree (67 : ℕ) ∧ Squarefree (115 : ℕ) ∧ Squarefree (83 : ℕ) := by
  decide +kernel

theorem small_discriminants :
    threshold 3 = 2 ∧ threshold 4 = 2 ∧ threshold 7 = 3 ∧ threshold 8 = 3 ∧
    threshold 11 = 4 ∧ threshold 12 = 4 ∧ threshold 15 = 4 ∧ threshold 16 = 4 ∧
    threshold 19 = 5 ∧ threshold 20 = 5 := by decide +kernel

/-- The enumeration is exactly the count over the complete residue systems
for both coordinates of the affine equation, plus the point at infinity. -/
theorem pointCount_eq (p : ℕ) :
    pointCount p = 1 + ∑ x ∈ Finset.range p,
      ((Finset.range p).filter fun y : ℕ =>
        (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 - x + 1).card := by
  rw [pointCount, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]
  congr 1
  apply Finset.filter_congr
  intro y _
  rw [beq_iff_eq]
  change (y * y + x) ≡ (x * x * x + 1) [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, sub_add_eq_add_sub, eq_sub_iff_add_eq]
  push_cast
  ring_nf

/-- Changing from integer representatives to the residue ring counts each
affine solution once. The constant term accounts for the point at infinity. -/
theorem pointCount_zmod (p : ℕ) [NeZero p] :
    pointCount p = 1 + ∑ x : ZMod p,
      (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x + 1).card := by
  rw [pointCount_eq]
  have hinj (x : ℕ) (hx : x ∈ Finset.range p) (y : ℕ) (hy : y ∈ Finset.range p)
      (he : (x : ZMod p) = y) : x = y := by
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hv
  congr 1
  refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) hinj
    (fun x _ => ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩) ?_
  intro x _
  apply Finset.card_bij (fun (y : ℕ) _ => (y : ZMod p))
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro y hy z hz
    exact hinj y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
  · intro y hy
    refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.val_lt, ?_⟩,
      ZMod.natCast_zmod_val y⟩
    rw [ZMod.natCast_zmod_val]
    exact (Finset.mem_filter.mp hy).2

/-- The trace from the point count for the opening equation. -/
def traceAt (p : ℕ) : ℤ := (p : ℤ) + 1 - pointCount p

/-- The index cannot hide a square factor in a squarefree Frobenius discriminant. -/
theorem squarefree_index {D : ℕ} (hs : Squarefree D) (φ : O.R)
    (h : 4 * norm φ - trace φ ^ 2 = (D : ℤ)) :
    φ.im.natAbs = 1 ∧ O.disc.natAbs = D := by
  have hd : φ.im ^ 2 * O.disc = -(D : ℤ) := by
    rw [← trace_norm_discriminant]
    linarith
  have he := congrArg Int.natAbs hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast] at he
  have hi : φ.im.natAbs = 1 := Nat.isUnit_iff.mp
    (hs _ ⟨O.disc.natAbs, by rw [← sq, he]⟩)
  exact ⟨hi, by simpa [hi] using he⟩

/-- Each row records the arithmetic and applies to *every* order containing
an element with the stated Frobenius trace and norm. Existence is included. -/
def TableRow (p : ℕ) (a : ℤ) (D b : ℕ) : Prop :=
  p.Prime ∧ traceAt p = a ∧ ¬(p : ℤ) ∣ a ∧ 4 * (p : ℤ) - a ^ 2 = D ∧
  Squarefree D ∧ threshold D = b ∧
  (∃ (O : ImaginaryOrder) (φ : O.R), norm φ = p ∧ trace φ = a) ∧
  ∀ (O : ImaginaryOrder) (φ : O.R), norm φ = p → trace φ = a →
    φ.im.natAbs = 1 ∧ O.disc = -(D : ℤ) ∧ graph φ ∈ newClasses O ∧
    degH (graph φ) = (p : ℤ) + 1 ∧ IsLeast (degH '' newClasses O) (b : ℤ)

private theorem tableRow_of_count {p D b : ℕ} {a : ℤ} (hp : p.Prime)
    (ht : traceAt p = a) (ha : ¬(p : ℤ) ∣ a)
    (hd : 4 * (p : ℤ) - a ^ 2 = D) (hD : 0 < D) (hs : Squarefree D)
    (hb : threshold D = b) : TableRow p a D b := by
  refine ⟨hp, ht, ha, hd, hs, hb, ?_, ?_⟩
  · let O : ImaginaryOrder := ⟨a, p, by omega⟩
    refine ⟨O, (⟨0, 1⟩ : O.R), ?_, ?_⟩ <;>
      simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def, O]
  · intro O φ hq htφ
    obtain ⟨hi, hΔ⟩ := squarefree_index hs φ (by rw [hq, htφ, hd])
    have hdisc := disc_abs O
    have hmin : threshold O.disc.natAbs = b := by rw [hΔ, hb]
    refine ⟨hi, by omega, ?_, by rw [graph_degree, hq], ?_⟩
    · exact ⟨by change φ.im ≠ 0; omega, norm_nonneg φ, zero_le_one, by simp [graph]⟩
    · rw [← hmin]
      exact lattice_min_degree O

/-- The Section 1 example, tabulated at the end of Section 3. The j-invariant
is also used in the fixed-curve application in Section 7. -/
theorem section_1_table :
    openingCurve.j = -6912 / 23 ∧
    TableRow 29 (-7) 67 9 ∧ TableRow 31 (-3) 115 11 ∧ TableRow 41 (-9) 83 10 := by
  obtain ⟨h67, h115, h83⟩ := squarefree_table
  have h29 : traceAt 29 = -7 := by norm_num [traceAt, pointCount_29]
  have h31 : traceAt 31 = -3 := by norm_num [traceAt, pointCount_31]
  have h41 : traceAt 41 = -9 := by norm_num [traceAt, pointCount_41]
  refine ⟨openingCurve_j, tableRow_of_count ?_ h29 ?_ ?_ ?_ h67 ?_,
    tableRow_of_count ?_ h31 ?_ ?_ ?_ h115 ?_, tableRow_of_count ?_ h41 ?_ ?_ ?_ h83 ?_⟩ <;>
    decide +kernel

end Proofs.EllipticThresholds.ET_A1
