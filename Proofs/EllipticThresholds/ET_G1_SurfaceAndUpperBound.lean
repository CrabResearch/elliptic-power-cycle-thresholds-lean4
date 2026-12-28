import Proofs.EllipticThresholds.ET_A1_LatticeMin
import Proofs.EllipticThresholds.ET_A2_SL2Dimensions

/-!
# Paper G, §§1–4. Effective divisors and the upper degree threshold

We work in the Hermitian lattice of SH_G4 and the split exterior coordinates
of ET_A2. The geometric inputs for the square are listed in `Surface` and
`QuotientTest`. In particular primitivity, effectivity of a minimizing
matrix and the existence of a minimizing curve are conclusions.

For the higher powers we give the coordinates of the **unprojected**
disjoint products, including the axis terms. The degree cutoff is imposed
on these individual products. We derive the odd projection and symmetric
lift in their span. The passage from these coordinates to a cycle class
map on a variety is stated separately.
-/

noncomputable section
namespace Proofs.EllipticThresholds.ET_G1

open Finset Module Proofs.Shared.SH_G4
open Proofs.EllipticThresholds.ET_A1 Proofs.EllipticThresholds.ET_A2

variable {ι K : Type*} [Field K] {O : ImaginaryOrder}

/-- Pair off any specified number of pairs, without ordering the index type. -/
theorem diagram_exists [DecidableEq ι] (K : Type*) [Field K] (s : Finset ι) (t : ℕ)
    (h : 2*t ≤ s.card) : ∃ d : Finset ι → K, Diagram s t d := by
  induction t generalizing s with
  | zero => exact ⟨_, .sym s⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have hs := card_erase_of_mem hi
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (s.erase i).card by omega)
    obtain ⟨d, hd⟩ := ih ((s.erase i).erase k) (by rw [card_erase_of_mem hk]; omega)
    exact ⟨_, .alt hi (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm hd⟩

/-! ## The geometric interface for the square -/

/-- A test for the quotient by a reduced identity component B. For each
n > 1 the groups can be taken on a common flat cover of a test scheme.
This uses generalized points, including for non-étale torsion. The second
lift is local divisibility in the kernel. -/
structure QuotientTest (B : H2 O) (n : ℕ) where
  A : Type
  Q : Type
  T : Type
  [groupA : AddCommGroup A]
  [groupQ : AddCommGroup Q]
  [groupT : AddCommGroup T]
  q : A →+ Q
  inclusion : Q →+ T
  mono : Function.Injective inclusion
  phi : H2 O →+ (A →+ T)
  factor : ∀ x, phi B x = inclusion (q x)
  torsion : ∃ y : Q, y ≠ 0 ∧ n • y = 0
  lift : Function.Surjective q
  divide : ∀ a, q a = 0 → ∃ b, q b = 0 ∧ n • b = a

attribute [instance] QuotientTest.groupA QuotientTest.groupQ QuotientTest.groupT

/-- Correct a lift by a point of B and test the polarisation map on it. -/
theorem quotient_not_divisible {B : H2 O} {n : ℕ} (Q : QuotientTest B n)
    (L : H2 O) : n • L ≠ B := by
  obtain ⟨y, hy, hny⟩ := Q.torsion
  obtain ⟨x, hx⟩ := Q.lift y
  obtain ⟨b, hb, hnb⟩ := Q.divide (n • x) (by rw [map_nsmul, hx, hny])
  have hz : n • (x-b) = 0 := by rw [smul_sub, hnb, sub_self]
  intro he
  apply hy
  apply Q.mono
  have hf := Q.factor (x-b)
  have hphi := congrArg Q.phi he
  rw [map_sub Q.q, hx, hb, sub_zero, ← hphi, map_nsmul, AddMonoidHom.nsmul_apply,
    ← map_nsmul, hz, map_zero] at hf
  exact hf.symm.trans (map_zero _).symm

theorem primitive_identity_component {B : H2 O} (hp : 0 < degH B)
    (h : ∀ n : ℕ, 1 < n → Nonempty (QuotientTest B n)) : Primitive B := by
  intro n L he
  rcases Nat.lt_trichotomy n 1 with hn | hn | hn
  · rw [← he, degH_nsmul, show n = 0 by omega] at hp
    simp at hp
  · exact hn
  · exact False.elim (quotient_not_divisible (h n hn).some L he)

/-- Z indexes the numerical classes of irreducible reduced curves.
Finite sums with positive integral multiplicities include the empty divisor. -/
def Effective (Z : ι → H2 O) (M : H2 O) : Prop :=
  ∃ (s : Finset ι) (m : ι → ℕ), (∀ i ∈ s, 0 < m i) ∧ ∑ i ∈ s, m i • Z i = M

/-- Geometric inputs under the NS identification. The three dimensions
are for a line bundle in class M. Duality uses the trivial canonical
bundle. The fibre input only concerns row classes and allows arbitrary
scheme multiplicity. -/
structure Surface (Z : ι → H2 O) where
  positive : ∀ i, 0 < degH (Z i)
  translate : ∀ i k, 0 ≤ inter O (Z i) (Z k)
  h₀ : H2 O → ℕ
  h₁ : H2 O → ℕ
  h₂ : H2 O → ℕ
  rr : ∀ M, 2 * ((h₀ M : ℤ) - h₁ M + h₂ M) = inter O M M
  divisor : ∀ M, 0 < h₀ M → Effective Z M
  duality : ∀ M, 0 < h₂ M → Effective Z (-M)
  fibre : ∀ u v : O.R, u ≠ 0 → ∃ (i : ι) (k : ℕ), 0 < k ∧
    rowClass u v = k • Z i ∧ ∀ n : ℕ, 1 < n → Nonempty (QuotientTest (Z i) n)

variable {Z : ι → H2 O} {M : H2 O}

theorem effective_nef (S : Surface Z) (h : Effective Z M) :
    0 ≤ inter O M M ∧ 0 ≤ degH M := by
  obtain ⟨s, m, _, rfl⟩ := h
  constructor
  · rw [map_sum (inter O), LinearMap.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [map_sum]
    refine sum_nonneg fun k _ => ?_
    rw [map_nsmul (inter O), LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (S.translate i k))
  · unfold degH
    rw [map_sum]
    exact sum_nonneg fun i _ => by
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_nonneg (Int.natCast_nonneg _) (S.positive i).le

theorem surface_rr (S : Surface Z) (hd : 0 < degH M) (hs : 0 < inter O M M) :
    Effective Z M := by
  have h₂ : S.h₂ M = 0 := by
    by_contra! h
    have hneg := (effective_nef S (S.duality M (by omega))).2
    rw [degH_eq] at hd hneg
    simp only [Prod.fst_neg, Prod.snd_neg] at hneg
    omega
  exact S.divisor M (by have := S.rr M; omega)

/-- In the balanced matrix the imaginary coordinate is one. Thus if
aM = kB then a = k·im(B), and cancellation gives B = im(B)·M. -/
theorem boundary_cancel {a k : ℕ} {B : H2 O} (ha : 0 < a) (hk : 0 < k)
    (he : a • M = k • B) (hi : M.2.2.im = 1) (hp : Primitive B) : B = M := by
  have h : (a : ℤ) = (k : ℤ) * B.2.2.im := by
    simpa [hi] using congrArg (fun X : H2 O => X.2.2.im) he
  have hpos : 0 < B.2.2.im :=
    pos_of_mul_pos_right (by rw [← h]; omega) (Int.natCast_nonneg k)
  let v := B.2.2.im.toNat
  have hv : a = k*v := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, show (v : ℤ) = B.2.2.im from Int.toNat_of_nonneg hpos.le, h]
  rw [hv, mul_smul] at he
  have he' : v • M = B := by
    have cancel (X Y : H2 O) (e : k • X = k • Y) : X = Y := by
      have hn : (k : ℤ) ≠ 0 := by omega
      ext
      · exact mul_left_cancel₀ hn (by simpa using congrArg Prod.fst e)
      · exact mul_left_cancel₀ hn (by simpa using congrArg (fun U : H2 O => U.2.1) e)
      · exact mul_left_cancel₀ hn (by simpa using congrArg (fun U : H2 O => U.2.2.re) e)
      · exact mul_left_cancel₀ hn (by simpa using congrArg (fun U : H2 O => U.2.2.im) e)
    exact cancel _ _ he
  rwa [hp v M he', one_smul, eq_comm] at he'

theorem boundary_curve (S : Surface Z) (hm : M ∈ newClasses O)
    (hi : M.2.2.im = 1) (hs : inter O M M = 0) :
    ∃ i, Z i = M ∧ Primitive (Z i) := by
  have hn := minNorm_le hm.1
  have hd := disc_abs O
  have hneg : O.disc < 0 := O.negative
  have hpos : 0 < M.1 := by
    by_contra! h
    have hz : M.1 = 0 := le_antisymm h hm.2.1
    have hle := hm.2.2.2
    rw [hz, zero_mul] at hle
    unfold minNorm at hn
    omega
  have hu : (M.1 : O.R) ≠ 0 := by
    intro h
    exact hpos.ne' (congrArg QuadraticAlgebra.re h)
  obtain ⟨i, k, hk, he, ht⟩ := S.fibre M.1 (-star M.2.2) hu
  have hp := primitive_identity_component (S.positive i) ht
  refine ⟨i, boundary_cancel (a := M.1.toNat) (by omega) hk ?_ hi hp, hp⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hpos.le, boundary_row M hs, he]

/-- The minimizing class itself is represented by one reduced curve. -/
theorem minimum_curve (S : Surface Z) :
    ∃ i, Z i = balanced O (threshold O.disc.natAbs) := by
  obtain ⟨hm, hd, _, hi, _⟩ := minimum_witness O
  have hs := ((mem_newClasses_iff _).mp hm).2.1
  rcases hs.eq_or_lt with hz | hp
  · obtain ⟨i, he, _⟩ := boundary_curve S hm hi hz.symm
    exact ⟨i, he⟩
  have hpos : 0 < (threshold O.disc.natAbs : ℤ) := by exact_mod_cast threshold_pos O
  obtain ⟨s, m, hmul, he⟩ := surface_rr S (hpos.trans_eq hd.symm) hp
  obtain ⟨hc, hone⟩ := minimal_decomposition Z s m
    (fun i => ⟨S.translate i i, S.positive i⟩) hmul (by rw [he, hi]; decide) (he ▸ hd)
  obtain ⟨i, rfl⟩ := card_eq_one.mp hc
  exact ⟨i, by simpa [hone i (mem_singleton_self i)] using he⟩

def newDegrees (Z : ι → H2 O) : Set ℤ :=
  {d | ∃ M, Effective Z M ∧ rationalCoords M ∉ oldSpan O ∧ degH M = d}

theorem curve_effective (Z : ι → H2 O) (i : ι) : Effective Z (Z i) :=
  ⟨{i}, fun _ => 1, by simp, by simp⟩

/-- Theorem 1.1 in NS coordinates, for every realization of the geometric
inputs above. The witness specifies the off-diagonal entry, also used in §4. -/
theorem theorem_1_1_surface_rr_and_primitive (S : Surface Z) :
    IsLeast (newDegrees Z) (↑⌈2 * Real.sqrt ↑⌈(O.disc.natAbs : ℝ) / 4⌉₊⌉₊ : ℤ) ∧
    ∃ i, Z i = balanced O (threshold O.disc.natAbs) ∧ Primitive (Z i) ∧
      rationalCoords (Z i) ∉ oldSpan O ∧ degH (Z i) = (threshold O.disc.natAbs : ℤ) := by
  rw [← threshold_eq_ceil]
  obtain ⟨i, hi⟩ := minimum_curve S
  obtain ⟨hm, hd, hp, _⟩ := minimum_witness O
  have hn := ((mem_newClasses_iff _).mp hm).1
  refine ⟨⟨⟨Z i, curve_effective Z i, hi.symm ▸ hn, hi.symm ▸ hd⟩, ?_⟩,
    i, hi, by rw [hi]; exact hp, by rw [hi]; exact hn, by rw [hi]; exact hd⟩
  rintro _ ⟨M, he, hnew, rfl⟩
  exact degree_lower_bound ((mem_newClasses_iff _).mpr ⟨hnew, effective_nef S he⟩)

/-- The three numerical thresholds become minima for every corresponding
surface with the indicated Frobenius data. -/
def SurfaceRow (p : ℕ) (a : ℤ) (b : ℕ) : Prop :=
  ∀ (O : ImaginaryOrder) (φ : O.R), QuadraticAlgebra.norm φ = p →
    QuadraticAlgebra.trace φ = a → ∀ {I : Type} (Z : I → H2 O), Surface Z →
      IsLeast (newDegrees Z) (b : ℤ) ∧ ∃ i, Z i = balanced O b

theorem surface_table_row {p D b : ℕ} {a : ℤ} (h : TableRow p a D b) :
    SurfaceRow p a b := by
  intro O φ hn ht I Z S
  obtain ⟨_, _, _, _, _, hb, _, hO⟩ := h
  obtain ⟨_, hd, _⟩ := hO O φ hn ht
  have he : threshold O.disc.natAbs = b := by simp [hd, hb]
  rw [← he, threshold_eq_ceil]
  exact ⟨(theorem_1_1_surface_rr_and_primitive S).1, by
    rw [← threshold_eq_ceil]; exact minimum_curve S⟩

theorem surface_table :
    SurfaceRow 29 (-7) 9 ∧ SurfaceRow 31 (-3) 11 ∧ SurfaceRow 41 (-9) 10 := by
  obtain ⟨_, h29, h31, h41⟩ := section_1_table
  exact ⟨surface_table_row h29, surface_table_row h31, surface_table_row h41⟩

/-! ## Individual disjoint products in split exterior coordinates -/

variable {m r j t n : ℕ}

/-- The two embeddings of the original order generator, in the chosen
eigenbasis. In particular the alternating class corresponds to 1. -/
structure Splitting (O : ImaginaryOrder) (K : Type*) [Field K] where
  α : K
  β : K
  sum : α + β = O.t
  product : α * β = O.N

theorem splitting_exists (O : ImaginaryOrder) (K : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] : Nonempty (Splitting O K) := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (O.disc : K) (by decide : 0 < 2)
  refine ⟨⟨((O.t : K) + δ) / 2, ((O.t : K) - δ) / 2, by ring, ?_⟩⟩
  simp only [ImaginaryOrder.disc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hδ
  linear_combination -hδ / 4

def left (D : Splitting O K) (M : H2 O) : K := M.2.2.re + M.2.2.im * D.α
def right (D : Splitting O K) (M : H2 O) : K := M.2.2.re + M.2.2.im * D.β

abbrev witness (O : ImaginaryOrder) := balanced O (threshold O.disc.natAbs)

theorem mixed_discriminant (D : Splitting O K) :
    (left D (witness O) - right D (witness O)) ^ 2 = O.disc := by
  simp only [left, right, witness, balanced, generator_im, Int.cast_one, one_mul,
    add_sub_add_left_eq_sub, ImaginaryOrder.disc, Int.cast_sub, Int.cast_pow,
    Int.cast_mul, Int.cast_ofNat, ← D.sum, ← D.product]
  ring

theorem mixed_nonzero [CharZero K] (D : Splitting O K) :
    left D (witness O) - right D (witness O) ≠ 0 := by
  intro h
  have he := mixed_discriminant D
  rw [h, zero_pow (by decide : 2 ≠ 0)] at he
  exact (show O.disc < 0 from O.negative).ne (by exact_mod_cast he.symm)

/-- Only the diagonal and the balanced divisor will be needed. -/
def Factor (O : ImaginaryOrder) (M : H2 O) : Prop := M = diagonal O ∨ M = witness O

/-- Both kinds of factors can be taken irreducible and reduced. -/
theorem factor_curve (S : Surface Z) (h : Factor O M) : M ∈ Set.range Z := by
  rcases h with rfl | rfl
  · obtain ⟨i, k, _, he, _⟩ := S.fibre 1 (-1) one_ne_zero
    rw [rowClass_graph, graph, map_one] at he
    have h₁ : 1 = k * (Z i).1.natAbs := by
      simpa [nsmul_eq_mul, Int.natAbs_mul] using
        congrArg (fun U : H2 O => U.1.natAbs) he
    have hk := Nat.eq_one_of_dvd_one (show k ∣ 1 from ⟨_, h₁⟩)
    exact ⟨i, by simpa [diagonal, hk] using he.symm⟩
  · obtain ⟨i, hi, _⟩ := (theorem_1_1_surface_rr_and_primitive S).2
    exact ⟨i, hi⟩

abbrev Sites (m : ℕ) := Finset (Fin m)

/-- Sign from moving the two odd entries past the remaining odd entries
into factor order. The point and whole-curve slots commute with everything. -/
def shuffle (K : Type*) [Field K] (i k : Fin m) (s : Sites m) : K :=
  (-1 : K) ^ (((s.erase i).filter (· < i)).card +
    (((s.erase i).erase k).filter (· < k)).card)

def xy (K : Type*) [Field K] (i k : Fin m) (A : Sites m) : K :=
  if i ∈ A ∧ k ∉ A then 1 else 0

def mixed (D : Splitting O K) (M : H2 O) (i k : Fin m) (A : Sites m) : K :=
  left D M * xy K i k A - right D M * xy K k i A

/-- Full class of a divisor in the two indicated positions. Inverting the
first coordinate changes only its H¹ ⊗ H¹ part. The local orientation
chooses the diagonal mixed tensor to be XY − YX (reversing the convention
just exchanges the two inversion choices). -/
def divisorFactor (D : Splitting O K) (M : H2 O) (i k : Fin m) (s : Sites m)
    (inv : Bool) : ExteriorZero K m r := fun C A =>
  if i ∈ C.odd ∧ k ∈ C.odd then
    (if inv then -1 else 1) * shuffle K i k (s ∩ C.odd) * mixed D M i k A.val
  else if i ∉ C.odd ∧ k ∉ C.odd then
    if i ∈ C.pts ∧ k ∉ C.pts then M.1
    else if k ∈ C.pts ∧ i ∉ C.pts then M.2.1 else 0
  else 0

/-- The accumulated natural number is exactly the product of the degrees
of the curve factors. This recursion enforces disjointness and exhausts s.
No projection or linear combination is a constructor. -/
inductive RawProduct (D : Splitting O K) (P : H2 O → Prop) (r : ℕ) :
    Sites m → ℕ → ExteriorZero K m r → Prop where
  | empty : RawProduct D P r ∅ 1 1
  | step {s : Sites m} {i k : Fin m} {M : H2 O} {n : ℕ} {x : ExteriorZero K m r}
      (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k) (hm : P M) (inv : Bool)
      (prev : RawProduct D P r ((s.erase i).erase k) n x) :
      RawProduct D P r s ((degH M).toNat * n) (divisorFactor D M i k s inv * x)

abbrev Product (D : Splitting O K) (r : ℕ) := RawProduct (m := m) D (Factor O) r

/-- Fix the complementary positions as points and whole curves. -/
def frame (K : Type*) [Field K] (B : Block m r) : ExteriorZero K m r :=
  fun C _ => if C.odd ⊆ B.odd ∧ C.pts \ B.odd = B.pts then 1 else 0

/-- In this product all factor dimensions are zero or one, so every
denominator factorial is 1. The numerator is (m-r)!. -/
def productCycles (D : Splitting O K) (m r : ℕ) (degree : ℕ) (z : ExteriorZero K m r) : Prop :=
  ∃ (B : Block m r) (n : ℕ) (x : ExteriorZero K m r), Product D r B.odd n x ∧
    degree = (m-r).factorial * n ∧ z = frame K B * x

/-- A family of effective classes indexed by their integral degrees. -/
abbrev Cycles (K : Type*) (m r : ℕ) := ℕ → ExteriorZero K m r → Prop

def W (E : Cycles K m r) (cutoff : ℝ) : Submodule K (ExteriorZero K m r) :=
  Submodule.span K {x | ∃ d : ℕ, (d : ℝ) ≤ cutoff ∧ E d x}

/-- Auxiliary spans before the point/whole-curve positions are fixed. -/
def products (D : Splitting O K) (r : ℕ) (s : Sites m) (n : ℕ) :
    Submodule K (ExteriorZero K m r) :=
  Submodule.span K {x | ∃ a ≤ n, Product D r s a x}

def oddPart (s : Sites m) (f : Sites m → K) : ExteriorZero K m r :=
  fun C A => if s ⊆ C.odd then f A.val else 0

variable {s : Sites m} {i k : Fin m} {D : Splitting O K} {f : Sites m → K}

theorem products_mono {a : ℕ} (h : a ≤ n) : products D r s a ≤ products D r s n := by
  apply Submodule.span_mono
  rintro _ ⟨c, hc, hx⟩
  exact ⟨c, hc.trans h, hx⟩

theorem products_step (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k) (hm : Factor O M)
    (inv : Bool) {x : ExteriorZero K m r}
    (hx : x ∈ products D r ((s.erase i).erase k) n) :
    divisorFactor D M i k s inv * x ∈ products D r s ((degH M).toNat * n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hp⟩ := hx
    exact Submodule.subset_span ⟨_, Nat.mul_le_mul_left _ ha, .step hi hk hne hm inv hp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem odd_step [CharZero K] (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k) (hm : Factor O M)
    (hf : oddPart ((s.erase i).erase k) f ∈ products D r ((s.erase i).erase k) n) :
    oddPart s (fun A => mixed D M i k A * f A) ∈ products D r s ((degH M).toNat * n) := by
  let L := products D r s ((degH M).toNat * n)
  have h := L.sub_mem (products_step hi hk hne hm false hf) (products_step hi hk hne hm true hf)
  have he : divisorFactor D M i k s false * oddPart ((s.erase i).erase k) f -
      divisorFactor D M i k s true * oddPart ((s.erase i).erase k) f =
      (2 * shuffle K i k s) • (oddPart s (fun A => mixed D M i k A * f A) :
        ExteriorZero K m r) := by
    funext C A
    by_cases hs : s ⊆ C.odd
    · have hsub := ((erase_subset k (s.erase i)).trans (erase_subset i s)).trans hs
      simp [divisorFactor, oddPart, hs, hsub, hs hi, hs hk, inter_eq_left.mpr hs]
      ring
    · by_cases hp : i ∈ C.odd ∧ k ∈ C.odd
      · have hn : ¬ (s.erase i).erase k ⊆ C.odd := by
          intro ht
          apply hs
          intro a ha
          by_cases hai : a = i
          · exact hai.symm ▸ hp.1
          by_cases hak : a = k
          · exact hak.symm ▸ hp.2
          exact ht (mem_erase.mpr ⟨hak, mem_erase.mpr ⟨hai, ha⟩⟩)
        simp [oddPart, hs, hn]
      · simp [divisorFactor, oddPart, hs, hp]
  rw [he] at h
  have hn : 2 * shuffle K i k s ≠ 0 := by simp [shuffle]
  simpa only [inv_smul_smul₀ hn] using L.smul_mem (2 * shuffle K i k s)⁻¹ h

theorem threshold_two (O : ImaginaryOrder) : 2 ≤ threshold O.disc.natAbs := by
  have h := (threshold_le_iff O.disc.natAbs 1)
  have hn : O.disc < 0 := O.negative
  have := disc_abs O
  unfold minNorm at h
  norm_num at h
  omega

theorem alternating_step [CharZero K] (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k)
    (hf : oddPart ((s.erase i).erase k) f ∈ products D r ((s.erase i).erase k) n) :
    oddPart s (pair i k f) ∈ products D r s (2 * n) := by
  have h := odd_step hi hk hne (M := diagonal O) (.inl rfl) hf
  have he : (fun A => mixed D (diagonal O) i k A * f A) = pair i k f := by
    funext A
    by_cases h₁ : i ∈ A <;> by_cases h₂ : k ∈ A <;>
      simp [mixed, xy, left, right, diagonal, pair, bit, h₁, h₂,
        show (1 : O.R).re = 1 from rfl, show (1 : O.R).im = 0 from rfl]
  rw [he, show (degH (diagonal O)).toNat = 2 by rw [degH_eq]; rfl] at h
  exact h

/-- On a free pair we can even separate the two orientations: subtract
the alternating tensor with coefficient β and divide by α − β. This
uses the diagonal at cost 2 ≤ b(E), and works over the splitting field. -/
theorem oriented_step [CharZero K] (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k)
    (hf : oddPart ((s.erase i).erase k) f ∈ products D r ((s.erase i).erase k) n) :
    oddPart s (fun A => xy K i k A * f A) ∈ products D r s (threshold O.disc.natAbs * n) := by
  let L := products D r s (threshold O.disc.natAbs * n)
  have hd : oddPart s (pair i k f) ∈ L :=
    products_mono (Nat.mul_le_mul_right n (threshold_two O)) (alternating_step hi hk hne hf)
  have hm := odd_step hi hk hne (M := witness O) (.inr rfl) hf
  rw [witness, balanced_degree, Int.toNat_natCast] at hm
  have h := L.sub_mem hm (L.smul_mem (right D (witness O)) hd)
  have he : oddPart s (fun A => mixed D (witness O) i k A * f A) -
      right D (witness O) • oddPart s (pair i k f) =
      (left D (witness O) - right D (witness O)) •
        (oddPart s (fun A => xy K i k A * f A) : ExteriorZero K m r) := by
    funext C A
    by_cases hs : s ⊆ C.odd
    · by_cases h₁ : i ∈ A.val <;> by_cases h₂ : k ∈ A.val <;>
        simp [oddPart, mixed, pair, xy, bit, hs, h₁, h₂]
      ring
    · simp [oddPart, hs]
  change oddPart s (fun A => mixed D (witness O) i k A * f A) -
    right D (witness O) • oddPart s (pair i k f) ∈ L at h
  rw [he] at h
  simpa only [inv_smul_smul₀ (mixed_nonzero D)] using
    L.smul_mem (left D (witness O) - right D (witness O))⁻¹ h

def placement (K : Type*) [Field K] (s X : Sites m) (A : Sites m) : K :=
  if A ∩ s = X then 1 else 0

/-- Pair each X with one Y. Different pairings can be used for different
placements. Thus summing the placements implements symmetrization without
assuming closure of the filtered span under a projector. -/
theorem placement_product [CharZero K] (D : Splitting O K) (r : ℕ)
    (hs : s.card = 2*j) {X : Sites m} (hx : X ⊆ s) (hc : X.card = j) :
    oddPart s (placement K s X) ∈ products D r s (threshold O.disc.natAbs ^ j) := by
  induction j generalizing s X with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    have hx' : X = ∅ := card_eq_zero.mp hc
    subst s X
    have h : (oddPart ∅ (placement K (∅ : Sites m) ∅) : ExteriorZero K m r) = 1 := by
      funext C A
      simp [oddPart, placement]
    rw [h, pow_zero]
    exact Submodule.subset_span ⟨1, le_rfl, .empty⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (s \ X).card by
      rw [card_sdiff_of_subset hx]; omega)
    obtain ⟨hks, hkx⟩ := mem_sdiff.mp hk
    have hne : i ≠ k := by grind
    have hsub : X.erase i ⊆ (s.erase i).erase k := by
      intro a ha
      exact mem_erase.mpr ⟨by grind, mem_erase.mpr ⟨(mem_erase.mp ha).1, hx (mem_erase.mp ha).2⟩⟩
    have hcard : ((s.erase i).erase k).card = 2*j := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hks⟩), card_erase_of_mem (hx hi)]
      omega
    have he : placement K s X =
        fun A => xy K i k A * placement K ((s.erase i).erase k) (X.erase i) A := by
      funext A
      have iff' : A ∩ s = X ↔ (i ∈ A ∧ k ∉ A) ∧ A ∩ (s.erase i).erase k = X.erase i := by
        constructor
        · intro e
          obtain ⟨hiA, _⟩ := mem_inter.mp (show i ∈ A ∩ s by rwa [e])
          refine ⟨⟨hiA, fun h => hkx (e ▸ mem_inter.mpr ⟨h, hks⟩)⟩, ?_⟩
          ext a
          have ha := Finset.ext_iff.mp e a
          simp only [mem_erase, mem_inter] at ha ⊢
          grind
        · rintro ⟨⟨hia, hka⟩, e⟩
          ext a
          have ha := Finset.ext_iff.mp e a
          have his := hx hi
          simp only [mem_inter, mem_erase] at ha ⊢
          grind
      simp only [placement, xy, iff']
      split_ifs <;> simp_all only [one_mul, zero_mul] <;> tauto
    rw [he, pow_succ']
    exact oriented_step (hx hi) hks hne (ih hcard hsub (by rw [card_erase_of_mem hi]; omega))

/-- The normalizing factor is applied later by `construct`. Keep the
support condition on the number of X's until all pairs have been added. -/
def homogeneous (s : Sites m) (b : ℕ) (f : Sites m → K) (A : Sites m) : K :=
  if (A ∩ s).card = b then f A else 0

theorem sym_product [CharZero K] (D : Splitting O K) (r : ℕ) (hs : s.card = 2*j) :
    oddPart s (homogeneous s j (fun _ => (1 : K))) ∈
      products D r s (threshold O.disc.natAbs ^ j) := by
  have he : (oddPart s (homogeneous s j (fun _ => (1 : K))) : ExteriorZero K m r) =
      ∑ X ∈ s.powersetCard j, oddPart s (placement K s X) := by
    funext C A
    by_cases h : s ⊆ C.odd
    · simp [Finset.sum_apply, oddPart, h, homogeneous, placement, sum_ite_eq,
        mem_powersetCard, inter_subset_right]
    · simp [Finset.sum_apply, oddPart, h]
  rw [he]
  exact Submodule.sum_mem _ fun X hx => placement_product D r hs
    (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hx).2

private theorem inter_erase_card {A : Sites m} (hi : i ∈ s) (hk : k ∈ s)
    (h : (i ∈ A ∧ k ∉ A) ∨ (k ∈ A ∧ i ∉ A)) :
    (A ∩ s).card = (A ∩ (s.erase i).erase k).card + 1 := by
  have he : A ∩ (s.erase i).erase k = ((A ∩ s).erase i).erase k := by
    ext; simp only [mem_inter, mem_erase]; tauto
  rw [he]
  rcases h with ⟨hai,hak⟩ | ⟨hak,hai⟩
  · have hmem := mem_inter.mpr ⟨hai,hi⟩
    rw [erase_eq_of_notMem (by simp [hak]), card_erase_of_mem hmem]
    have := card_pos.mpr ⟨i, hmem⟩
    omega
  · have hmem := mem_inter.mpr ⟨hak,hk⟩
    rw [erase_eq_of_notMem (show i ∉ A ∩ s by simp [hai]), card_erase_of_mem hmem]
    have := card_pos.mpr ⟨k, hmem⟩
    omega

theorem diagram_product [CharZero K] (D : Splitting O K) (r : ℕ)
    (hd : Diagram s t f) (hs : s.card = 2*(j+t)) :
    oddPart s (homogeneous s (j+t) f) ∈
      products D r s (2^t * threshold O.disc.natAbs ^ j) := by
  induction hd with
  | sym s => simpa using sym_product D r hs
  | @alt s i k t d hi hk hne hd ih =>
    have hc : ((s.erase i).erase k).card = 2*(j+t) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hk⟩), card_erase_of_mem hi]
      omega
    have he : homogeneous s (j+(t+1)) (pair i k d) =
        pair i k (homogeneous ((s.erase i).erase k) (j+t) d) := by
      funext A
      by_cases h : (i ∈ A ∧ k ∉ A) ∨ (k ∈ A ∧ i ∉ A)
      · simp only [homogeneous, inter_erase_card hi hk h, ← Nat.add_assoc,
          Nat.add_right_cancel_iff, pair]
        split <;> simp
      · have iff' : i ∈ A ↔ k ∈ A := by tauto
        simp [homogeneous, pair, bit, iff']
    rw [he, pow_succ', mul_assoc]
    exact alternating_step hi hk hne (ih hc)

/-! ## Product degree and passage to the cumulative filtration -/

theorem block_sizes (B : Block m r) :
    (univ \ (B.odd ∪ B.pts)).card + B.half = m-r ∧ B.half ≤ min r (m-r) := by
  have h := card_le_univ (B.odd ∪ B.pts)
  rw [card_union_of_disjoint B.disj, Fintype.card_fin] at h
  rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint B.disj, card_univ,
    Fintype.card_fin]
  have := B.size
  have := B.degree
  omega

/-- In particular the factorial used by `productCycles` is the multinomial
of the actual dimensions, including all point and whole-curve positions. -/
theorem product_degree (B : Block m r) (n : ℕ) :
    let a := (univ \ (B.odd ∪ B.pts)).card
    (a + B.half + 0 * B.pts.card).factorial /
      ((1 : ℕ).factorial ^ a * (1 : ℕ).factorial ^ B.half * (0 : ℕ).factorial ^ B.pts.card) * n =
    (m-r).factorial * n := by
  simp [(block_sizes B).1]

/-- A uniform constant for the upper bound. -/
def upperConstant (m r : ℕ) : ℝ := (m-r).factorial * (2 : ℝ) ^ min r (m-r)

theorem upperConstant_pos (m r : ℕ) : 0 < upperConstant m r := by
  unfold upperConstant
  positivity

theorem disc_three (O : ImaginaryOrder) : 3 ≤ O.disc.natAbs := by
  have hneg : O.disc < 0 := O.negative
  have ha := disc_abs O
  rcases generator_cases O with h | h <;> omega

theorem threshold_bound (O : ImaginaryOrder) :
    (threshold O.disc.natAbs : ℝ) ≤ 2 * Real.sqrt O.disc.natAbs := by
  let d := O.disc.natAbs
  let N := minNorm d
  have hn : 4 * N ≤ d + 3 := by unfold N minNorm; omega
  have hd : 3 ≤ d := disc_three O
  have hu : 6 * (N : ℝ) + 3 ≤ 4 * (d : ℝ) := by
    exact_mod_cast (show 6 * N + 3 ≤ 4 * d by omega)
  have hc : (threshold d : ℝ) ≤ 2 * Real.sqrt N + 1 := by
    rw [threshold_eq_ceil, ← minNorm_eq_ceil]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt (minNorm d))).le
  refine hc.trans ?_
  change _ ≤ 2 * Real.sqrt d
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  nlinarith only [hu, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg d),
    sq_nonneg (Real.sqrt N - 1)]

def cutoff (O : ImaginaryOrder) (m r j : ℕ) : ℝ :=
  upperConstant m r * (O.disc.natAbs : ℝ) ^ ((j : ℝ) / 2)

theorem term_bound (O : ImaginaryOrder) (B : Block m r) {l : ℕ} (hl : l ≤ B.half)
    (hj : l ≤ j) :
    ((↑((m-r).factorial * (2^(B.half-l) * threshold O.disc.natAbs ^ l)) : ℝ)) ≤
      cutoff O m r j := by
  have hd : 1 ≤ (O.disc.natAbs : ℝ) := by
    exact_mod_cast (show 1 ≤ O.disc.natAbs by have := disc_three O; omega)
  have hs : 1 ≤ Real.sqrt O.disc.natAbs := by
    simpa using Real.sqrt_le_sqrt hd
  have he : (O.disc.natAbs : ℝ) ^ ((j : ℝ) / 2) = Real.sqrt O.disc.natAbs ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [cutoff, upperConstant, he]
  push_cast
  calc
    _ ≤ ((m-r).factorial : ℝ) * (2^(B.half-l) * (2 * Real.sqrt O.disc.natAbs)^l) := by
      gcongr
      exact threshold_bound O
    _ = ((m-r).factorial : ℝ) * 2^B.half * Real.sqrt O.disc.natAbs ^ l := by
      rw [mul_pow, ← mul_assoc ((2 : ℝ) ^ (B.half-l)), ← pow_add, Nat.sub_add_cancel hl,
        mul_assoc]
    _ ≤ _ := by
      gcongr
      · norm_num
      · exact (block_sizes B).2

theorem frame_products {x : ExteriorZero K m r} (B : Block m r)
    (hx : x ∈ products D r B.odd n) {c : ℝ} (hn : (↑((m-r).factorial * n) : ℝ) ≤ c) :
    frame K B * x ∈ W (productCycles D m r) c := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, hp⟩ := hx
    refine Submodule.subset_span ⟨(m-r).factorial * a, le_trans ?_ hn, B, a, x, hp, rfl, rfl⟩
    exact_mod_cast Nat.mul_le_mul_left (m-r).factorial ha
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem frame_diagram (B : Block m r) (f : Sites m → K) :
    let x := frame K B * oddPart B.odd (homogeneous B.odd B.half f)
    x B = restrict B.odd B.half f ∧ ∀ C, C ≠ B → x C = 0 := by
  have hpt (C : Block m r) : C.pts \ C.odd = C.pts :=
    sdiff_eq_self_of_disjoint C.disj.symm
  constructor
  · funext A
    obtain ⟨ha, hc⟩ := mem_powersetCard.mp A.property
    simp [oddPart, homogeneous, frame, hpt, inter_eq_left.mpr ha, hc, ET_A2.restrict]
  · intro C hne
    funext A
    by_cases he : B.odd ⊆ C.odd
    · have hno : ¬(C.odd ⊆ B.odd ∧ C.pts \ B.odd = B.pts) := by
        rintro ⟨hs,hp⟩
        have ho := Subset.antisymm hs he
        rw [← ho, hpt] at hp
        exact hne (Block.ext ho hp)
      simp [frame, hno]
    · simp [oddPart, he]

theorem generator_mem [CharZero K] {l : ℕ} (hl : l ≤ j) {c : K} {x : ExteriorZero K m r}
    (hx : x ∈ generators m r l c) (D : Splitting O K) :
    x ∈ W (productCycles D m r) (cutoff O m r j) := by
  obtain ⟨B, hb, f, hd, he, hz⟩ := hx
  have hp := diagram_product (j := l) D r hd (by have := B.size; omega)
  rw [Nat.add_sub_of_le hb] at hp
  have hm := frame_products B hp (term_bound O B hb hl)
  have hf := frame_diagram B f
  have eq : x = (c^l / ((2*l).choose l : K)) •
      (frame K B * oddPart B.odd (homogeneous B.odd B.half f)) := by
    funext C
    by_cases hh : C = B
    · subst C
      rw [he, Pi.smul_apply, hf.1]
      rfl
    · rw [hz C hh, Pi.smul_apply, hf.2 C hh, smul_zero]
  rw [eq]
  exact Submodule.smul_mem _ _ hm

/-- A nonzero pure class on any admissible block, with its exact
contraction coefficient. Existence includes the case of no free slots. -/
theorem pure_product [CharZero K] (D : Splitting O K) (B : Block m r) (hj : j ≤ B.half) :
    let c := left D (witness O) - right D (witness O)
    ∃ (f : Sites m → K) (x : V K m r j), Diagram B.odd (B.half-j) f ∧
      vector x B = construct B.odd B.half j f (c^j) ∧
      (∀ C, C ≠ B → vector x C = 0) ∧ x ≠ 0 ∧
      coefficient (vector x B) f = 2^(B.half-j) * c^j ∧
      vector x ∈ W (productCycles D m r) (cutoff O m r j) := by
  intro c
  obtain ⟨f, hf⟩ := diagram_exists K B.odd (B.half-j) (by have := B.size; omega)
  obtain ⟨x, he, hz, hn, _⟩ := construct_pure B hj hf (mixed_nonzero D)
  refine ⟨f, x, hf, he, hz, hn, ?_, generator_mem (c := c) le_rfl ⟨B, hj, f, hf, he, hz⟩ D⟩
  rw [he]
  exact construct_coefficient B.size hj hf _

theorem layer_upper [CharZero K] (D : Splitting O K) {l : ℕ} (hl : l ≤ j) (x : V K m r l) :
    vector x ∈ W (productCycles D m r) (cutoff O m r j) := by
  have hx := (span_constructions (mixed_nonzero D) (vector x) (j := l)).mpr ⟨x, rfl⟩
  exact (Submodule.span_le.mpr (fun _ h => generator_mem hl h D)) hx

theorem cumulative_upper [CharZero K] (D : Splitting O K) (m r j : ℕ) :
    Vle K m r j ≤ W (productCycles D m r) (cutoff O m r j) := by
  rintro _ ⟨x, rfl⟩
  change (∑ i, vector (x i)) ∈ _
  exact Submodule.sum_mem _ fun i _ => layer_upper D (Nat.le_of_lt_succ i.isLt) (x i)

/-- Theorem 2.1, upper half. The same C works for all imaginary orders
and all layers. Already the indicated subfamily of effective products
suffices in split coordinates. No lower-bound hypothesis is used. -/
theorem theorem_2_1_upper_bound [CharZero K] (D : Splitting O K) (m r : ℕ) :
    0 < upperConstant m r ∧
    (∀ j ≤ min r (m-r), Vle K m r j ≤ W (productCycles D m r)
      (upperConstant m r * (O.disc.natAbs : ℝ) ^ ((j : ℝ) / 2))) ∧
    (∀ j, finrank K (V K m r j) = u m r j - u m r (j+1)) ∧
    W (productCycles D m r) (cutoff O m r (min r (m-r))) = ⊤ := by
  refine ⟨upperConstant_pos m r, fun j _ => cumulative_upper D m r j,
    sl2_dim_formula K m r, top_unique ?_⟩
  rw [← last_scale K m r]
  exact cumulative_upper D m r _

/-- An orthogonal witness in the filtered span for every nonzero vector
of a middle layer. -/
theorem middle_product_pairings [CharZero K] (D : Splitting O K) (hm : m = 2*r)
    (x : V K m r j) (hn : x ≠ 0) :
    ∃ y : V K m r j, vector y ∈ W (productCycles D m r) (cutoff O m r j) ∧
      middlePair hm (vector x) (vector y) ≠ 0 ∧
      ∀ l, l ≠ j → ∀ z : V K m r l, middlePair hm (vector z) (vector y) = 0 := by
  obtain ⟨y, hy⟩ := middle_pairing_nondegenerate hm x hn
  exact ⟨y, layer_upper D le_rfl y, hy, fun _ h z => middle_pairing_orthogonality hm h z y⟩

theorem dimension_examples (K : Type*) [Field K] [CharZero K] :
    (through K 2 1 0, through K 2 1 1) = (3,4) ∧
    (through K 4 2 0, through K 4 2 1, through K 4 2 2) = (20,35,36) ∧
    (through K 6 3 0, through K 6 3 1, through K 6 3 2, through K 6 3 3) =
      (175,364,399,400) := by
  obtain ⟨h₂, _, _, h₄, h₆⟩ := dimension_table K
  exact ⟨h₂, h₄, h₆⟩

/-! ## Geometric realization and descent of the span -/

theorem effective_product (S : Surface Z) {x : ExteriorZero K m r}
    (h : Product D r s n x) : RawProduct D (Set.range Z) r s n x := by
  induction h with
  | empty => exact .empty
  | step hi hk hne hm inv _ ih => exact .step hi hk hne (factor_curve S hm) inv ih

section Descent
open scoped TensorProduct

variable {k H : Type*} [Field k] [Algebra k K] [AddCommGroup H] [Module k H]

/-- Splitting the Frobenius eigenlines does not change linear membership.
A functional on the quotient detecting a putative counterexample would
still detect it after scalar extension. -/
theorem span_descent (a : H →ₗ[k] ExteriorZero K m r)
    (ha : Function.Bijective (a.liftBaseChange K)) (U : Submodule k H)
    {x : H} (hx : a x ∈ Submodule.span K (a '' (U : Set H))) : x ∈ U := by
  by_contra hn
  have hq : U.mkQ x ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero U).mp h)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one k hq
  let e := LinearEquiv.ofBijective (a.liftBaseChange K) ha
  let f := ((Algebra.linearMap k K).comp (p.comp U.mkQ)).liftBaseChange K
  let L := f.comp e.symm.toLinearMap
  have hL (y : H) : L (a y) = algebraMap k K (p (U.mkQ y)) := by
    have he : e (1 ⊗ₜ[k] y) = a y := LinearMap.liftBaseChange_one_tmul _ _ _
    change f (e.symm (a y)) = _
    rw [← he, e.symm_apply_apply]
    exact LinearMap.liftBaseChange_one_tmul _ _ _
  have hle : Submodule.span K (a '' (U : Set H)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    change L (a y) = 0
    rw [hL, show U.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hy,
      map_zero, map_zero]
  have hz := LinearMap.mem_ker.mp (hle hx)
  rw [hL, hp, map_one] at hz
  exact one_ne_zero hz

/-- The geometric input in higher dimension is the product formula
for reduced irreducible factors *before* projection and averaging. For k = ℚℓ,
H is the descended weight-zero space, E d is the set of actual effective
cycle classes of degree d, and a is scalar extension in split coordinates. -/
def ExternalProducts (Z : ι → H2 O) (D : Splitting O K) (a : H →ₗ[k] ExteriorZero K m r)
    (E : ℕ → H → Prop) : Prop :=
  ∀ (B : Block m r) (n : ℕ) (x : ExteriorZero K m r),
    RawProduct D (Set.range Z) r B.odd n x →
    ∃ y, E ((m-r).factorial * n) y ∧ a y = frame K B * x

/-- Upper inclusion for any realization of the geometric input, over the
original field of coefficients. No assertion of span or of purity is
required of the cycle class map. -/
theorem upper_bound_of_cycle_map [CharZero K] (S : Surface Z) (D : Splitting O K)
    (a : H →ₗ[k] ExteriorZero K m r) (ha : Function.Bijective (a.liftBaseChange K))
    (E : ℕ → H → Prop) (he : ExternalProducts Z D a E) (j : ℕ) :
    ((Vle K m r j).restrictScalars k).comap a ≤
      Submodule.span k {y | ∃ d : ℕ, (d : ℝ) ≤ cutoff O m r j ∧ E d y} := by
  intro x hx
  apply span_descent a ha
  have h := cumulative_upper D m r j (show a x ∈ Vle K m r j from hx)
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨d, hd, B, n, z, hz, rfl, rfl⟩
  obtain ⟨y, hy, hay⟩ := he B n z (effective_product S hz)
  exact Submodule.subset_span ⟨y, Submodule.subset_span ⟨_, hd, hy⟩, hay⟩

end Descent

end Proofs.EllipticThresholds.ET_G1
