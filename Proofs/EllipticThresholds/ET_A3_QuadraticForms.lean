import Proofs.EllipticThresholds.ET_A2_SL2Dimensions
import Proofs.Shared.SH_G4_GeneralWeilAndElliptic

/-!
# Paper G, §§6–7. The integral symmetric quotient and the degree inequality

The local lattice calculation precedes the rational projector. We use the
coordinates of SH_G4, with the paper's upper-right entry given by -star β.

* The local calculation uses the full-order factorization property on
  torsion. The regular representation supplies an example at every prime.
* The tensor and number-theoretic results work with actual p-adic integers,
  rational intersections and the ET_A2 exterior pairing.
* The input from geometry is explicit in LocalAction, IntegralQuotients,
  TopProducts and Extraction. In particular the cycle class comparison,
  the fibre degree estimate and nefness are inputs to the arithmetic
  argument. No distributional statement about primes is used.
-/

noncomputable section
namespace Proofs.EllipticThresholds.ET_A3

open Finset Proofs.Shared.SH_G4 Proofs.EllipticThresholds.ET_A2
open QuadraticAlgebra (norm trace)

variable {p r j t : ℕ} {O : ImaginaryOrder}

/-- The ordinary trace excludes the characteristic from every divisor of
the Frobenius discriminant, including over non-prime fields. -/
theorem ord_disc_coprime_prime_power (hp : p.Prime) (hr : 0 < r) {a Δ : ℤ}
    (hdiv : Δ ∣ a ^ 2 - 4 * (p : ℤ) ^ r) (ha : ¬(p : ℤ) ∣ a) :
    ¬(p : ℤ) ∣ Δ := by
  intro h
  apply ha
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
  have H := dvd_add (h.trans hdiv) (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) hr.ne') 4)
  rwa [sub_add_cancel] at H

theorem ord_order_prime_power (hp : p.Prime) (hr : 0 < r) (φ : O.R)
    (hq : norm φ = (p : ℤ)^r) (ha : ¬(p : ℤ) ∣ trace φ) : ¬(p : ℤ) ∣ O.disc := by
  apply ord_disc_coprime_prime_power hp hr _ ha
  rw [← hq, trace_norm_discriminant]
  exact dvd_mul_left _ _

/-- Translation from the SH_G4 graph to the paper's Hermitian coordinates. -/
def paperCoordinates (M : H2 O) : H2 O := (M.1, M.2.1, -star M.2.2)

theorem paper_inter (M L : H2 O) :
    inter O (paperCoordinates M) (paperCoordinates L) = inter O M L := by
  simp only [inter_eq, paperCoordinates, star_neg, star_star, neg_mul_neg,
    QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-! ## The graph on an integral rank-two lattice -/

section Binary
variable {R : Type*} [CommRing R]

def q (a b c d x y : R) : R := c*x^2 + (d-a)*x*y - b*y^2

/-- Multiplying the two slots of the alternating tensor after applying
the endomorphism to the second slot. -/
theorem graph_quotient (a b c d x y : R) :
    x * (c*x + d*y) - y * (a*x + b*y) = q a b c d x y := by
  unfold q
  ring

theorem q_disc (a b c d : R) :
    (d-a)^2 - 4*c*(-b) = (a+d)^2 - 4*(a*d-b*c) := by ring

/-- In the basis v, ωv the form is det(v,ωv) times the order norm. -/
theorem cyclic_norm (a b c d x y s u : R) :
    q a b c d (s*x + u*(a*x+b*y)) (s*y + u*(c*x+d*y)) =
      q a b c d x y * (s^2 + (a+d)*s*u + (a*d-b*c)*u^2) := by
  unfold q
  ring

open MvPolynomial in
def graphPoly (a b c d : R) : MvPolynomial (Fin 2) R :=
  q (C a) (C b) (C c) (C d) (X 0) (X 1)

theorem eval_graphPoly (a b c d x y : R) :
    MvPolynomial.eval ![x,y] (graphPoly a b c d) = q a b c d x y := by
  simp [graphPoly, q]

end Binary

section Local
variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Coordinates of the action of ω. The last field is the torsion
factorization property of the full endomorphism order: an endomorphism
killing the ℓ-torsion factors through multiplication by ℓ. It is imposed
on the action of every order element, before forming the graph. -/
structure LocalAction (O : ImaginaryOrder) (ℓ : ℕ) [Fact ℓ.Prime] where
  a : ℤ_[ℓ]
  b : ℤ_[ℓ]
  c : ℤ_[ℓ]
  d : ℤ_[ℓ]
  tr : a+d = (O.t : ℤ_[ℓ])
  det : a*d-b*c = (O.N : ℤ_[ℓ])
  factors : ∀ z : O.R,
    PadicInt.toZMod ((z.re : ℤ_[ℓ]) + (z.im : ℤ_[ℓ])*a) = 0 →
    PadicInt.toZMod ((z.im : ℤ_[ℓ])*b) = 0 →
    PadicInt.toZMod ((z.im : ℤ_[ℓ])*c) = 0 →
    PadicInt.toZMod ((z.re : ℤ_[ℓ]) + (z.im : ℤ_[ℓ])*d) = 0 →
    ∃ w : O.R, z = (ℓ : O.R)*w

/-- The regular representation gives such an action at every prime,
including primes dividing the conductor. -/
def regularAction (O : ImaginaryOrder) (ℓ : ℕ) [Fact ℓ.Prime] : LocalAction O ℓ where
  a := 0
  b := -(O.N : ℤ_[ℓ])
  c := 1
  d := O.t
  tr := by simp
  det := by simp
  factors := by
    intro z hx _ hy _
    simp only [mul_zero, add_zero, mul_one, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    refine ⟨⟨x,y⟩, ?_⟩
    ext <;> simp [hx,hy]

namespace LocalAction
variable (A : LocalAction O ℓ)

def form (x y : ℤ_[ℓ]) := q A.a A.b A.c A.d x y

def poly := graphPoly A.a A.b A.c A.d

theorem discriminant :
    (A.d-A.a)^2 - 4*A.c*(-A.b) = (O.disc : ℤ_[ℓ]) := by
  rw [q_disc, A.tr, A.det, ImaginaryOrder.disc]
  push_cast
  ring

theorem nonscalar :
    ¬(PadicInt.toZMod A.c = 0 ∧ PadicInt.toZMod (A.d-A.a) = 0 ∧
      PadicInt.toZMod A.b = 0) := by
  rintro ⟨hc,hd,hb⟩
  let u : ℤ := (PadicInt.toZMod A.a).val
  have hu : PadicInt.toZMod (u : ℤ_[ℓ]) = PadicInt.toZMod A.a := by
    simp [u]
  simp only [map_sub, sub_eq_zero] at hd
  let z : O.R := ⟨-u,1⟩
  obtain ⟨w,hw⟩ := A.factors z
    (by simp [z, show (u : ZMod ℓ) = _ from (map_intCast PadicInt.toZMod u).symm.trans hu])
    (by simp [z,hb]) (by simp [z,hc])
    (by simp [z,hd, show (u : ZMod ℓ) = _ from (map_intCast PadicInt.toZMod u).symm.trans hu])
  have he := congrArg (fun v : O.R => v.im) hw
  have h1 : (ℓ : ℤ) ∣ 1 := ⟨w.im, by simpa [z] using he⟩
  exact (Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)).not_isUnit (isUnit_of_dvd_one h1)

private theorem unit_of_reduction {z : ℤ_[ℓ]} (h : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  by_contra hn
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := hn
  rw [← PadicInt.ker_toZMod] at hm
  exact h hm

/-- Three integral probes suffice even over the two-element residue field. -/
theorem represents_unit : ∃ x y, IsUnit (A.form x y) := by
  by_contra! h
  have H (x y) : PadicInt.toZMod (A.form x y) = 0 :=
    Classical.byContradiction fun hn => h x y (unit_of_reduction hn)
  have hc : PadicInt.toZMod A.c = 0 := by simpa [form,q] using H 1 0
  have hb : PadicInt.toZMod A.b = 0 := by simpa [form,q] using H 0 1
  exact A.nonscalar ⟨hc, by simpa [form,q,hc,hb] using H 1 1, hb⟩

/-- Equality of the two represented sets with the appropriate unit multiplier. -/
theorem norm_representation :
    ∃ e : ℤ_[ℓ], IsUnit e ∧ ∀ z : ℤ_[ℓ], (∃ x y, A.form x y = z) ↔
      ∃ s u : ℤ_[ℓ], e * (s^2 + (O.t : ℤ_[ℓ])*s*u + (O.N : ℤ_[ℓ])*u^2) = z := by
  obtain ⟨x,y,h⟩ := A.represents_unit
  obtain ⟨k,hk⟩ := h.exists_right_inv
  have hq (s u : ℤ_[ℓ]) :
      A.form (s*x + u*(A.a*x+A.b*y)) (s*y + u*(A.c*x+A.d*y)) =
      A.form x y * (s^2 + (O.t : ℤ_[ℓ])*s*u + (O.N : ℤ_[ℓ])*u^2) := by
    unfold form
    rw [cyclic_norm, A.tr, A.det]
  refine ⟨_, h, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨v,w,rfl⟩
    let s := k * ((A.c*x+A.d*y)*v - (A.a*x+A.b*y)*w)
    let u := k * (x*w-y*v)
    refine ⟨s,u,?_⟩
    rw [← hq]
    unfold form q at hk
    congr 1
    · dsimp [s,u]; linear_combination v * hk
    · dsimp [s,u]; linear_combination w * hk
  · rintro ⟨s,u,rfl⟩
    exact ⟨_,_,hq s u⟩

/-- Primitivity of every power as an actual polynomial, before averaging. -/
theorem primitive_power (j : ℕ) :
    MvPolynomial.map PadicInt.toZMod (A.poly ^ j) ≠ 0 := by
  obtain ⟨x,y,h⟩ := A.represents_unit
  intro he
  have hv := congrArg (MvPolynomial.eval ![PadicInt.toZMod x, PadicInt.toZMod y]) he
  apply ((h.pow j).map PadicInt.toZMod).ne_zero
  simpa [poly, graphPoly, form, q] using hv

end LocalAction

/-- The local integral symmetric quotient of Z (with the common sign
absorbed into the integral polynomial). There is no binomial denominator. -/
def LocalImage (A : LocalAction O ℓ) (j : ℕ) (β : ℚ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℤ_[ℓ],
    MvPolynomial.map PadicInt.Coe.ringHom P =
      MvPolynomial.C (β : ℚ_[ℓ]) * MvPolynomial.map PadicInt.Coe.ringHom (A.poly^j)

def IntegralAt (ℓ : ℕ) [Fact ℓ.Prime] (z : ℚ) : Prop :=
  ∃ u : ℤ_[ℓ], (u : ℚ_[ℓ]) = (z : ℚ_[ℓ])

private theorem eval_coe (v : Fin 2 → ℤ_[ℓ]) (P : MvPolynomial (Fin 2) ℤ_[ℓ]) :
    MvPolynomial.eval (fun i => (v i : ℚ_[ℓ])) (MvPolynomial.map PadicInt.Coe.ringHom P) =
      (MvPolynomial.eval v P : ℚ_[ℓ]) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add x y hx hy => simp only [map_add, hx, hy, PadicInt.coe_add]
  | mul_X x i hx => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hx,
      PadicInt.coe_mul]

theorem local_integral {A : LocalAction O ℓ} {β : ℚ} (h : LocalImage A j β) :
    IntegralAt ℓ β := by
  obtain ⟨x,y,hu⟩ := A.represents_unit
  obtain ⟨k,hk⟩ := (hu.pow j).exists_right_inv
  obtain ⟨P,hP⟩ := h
  let v : Fin 2 → ℤ_[ℓ] := ![x,y]
  have he := congrArg (MvPolynomial.eval (fun i => (v i : ℚ_[ℓ]))) hP
  rw [eval_coe, map_mul, MvPolynomial.eval_C, eval_coe, map_pow] at he
  have hq : MvPolynomial.eval v A.poly = A.form x y := eval_graphPoly _ _ _ _ _ _
  rw [hq] at he
  refine ⟨MvPolynomial.eval v P * k, ?_⟩
  rw [PadicInt.coe_mul, he, mul_assoc, ← PadicInt.coe_mul, hk, PadicInt.coe_one, mul_one]

theorem integralAt_iff (z : ℚ) : IntegralAt ℓ z ↔ ¬ ℓ ∣ z.den := by
  constructor
  · rintro ⟨u,hu⟩ hd
    have he : (z.den : ℤ_[ℓ]) * u = (z.num : ℤ_[ℓ]) := by
      apply Subtype.ext
      rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_natCast, hu]
      exact_mod_cast Rat.den_mul_eq_num z
    have hden : (z.den : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hnum : (ℓ : ℤ) ∣ z.num := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [hden] using (congrArg PadicInt.toZMod he).symm
    have hn : ℓ ∣ z.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hnum
    have h1 := Nat.dvd_gcd hn hd
    rw [z.reduced.gcd_eq_one] at h1
    exact (Fact.out : ℓ.Prime).not_dvd_one h1
  · intro hd
    exact ⟨⟨_, Padic.norm_rat_le_one hd⟩, rfl⟩

theorem integral_mul_sq {β : ℚ} (h : IntegralAt ℓ β) (n : ℕ) :
    IntegralAt ℓ (n * β^2) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨(n : ℤ_[ℓ])*u^2, by simp only [PadicInt.coe_mul, PadicInt.coe_natCast,
    PadicInt.coe_pow, hu, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]⟩

/-- Cancellation at the characteristic needs a unit only for Δ,
even if the central binomial coefficient vanishes modulo p. -/
theorem integral_cancel {z : ℚ} {D : ℤ} (hD : ¬(ℓ : ℤ) ∣ D)
    (n : ℤ) (he : z * D = n) : IntegralAt ℓ z := by
  have hu : IsUnit (D : ℤ_[ℓ]) := by
    apply LocalAction.unit_of_reduction
    rwa [map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨k,hk⟩ := hu.exists_right_inv
  refine ⟨(n : ℤ_[ℓ])*k, ?_⟩
  have hh : (z : ℚ_[ℓ]) * D = n := by exact_mod_cast he
  rw [PadicInt.coe_mul, PadicInt.coe_intCast, ← hh, mul_assoc, ← PadicInt.coe_intCast,
    ← PadicInt.coe_mul, hk, PadicInt.coe_one, mul_one]

end Local

theorem global_integral {z : ℚ} (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], IntegralAt ℓ z) :
    ∃ n : ℤ, (n : ℚ) = z := by
  refine ⟨z.num, (Rat.den_eq_one_iff z).mp ?_⟩
  by_contra hne
  obtain ⟨ℓ,hℓ,hd⟩ := Nat.exists_prime_and_dvd hne
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  exact (integralAt_iff z).mp (h ℓ) hd

/-! ## The split symmetric line in the middle exterior pairing -/

def dJ (j : ℕ) := 2^(2*j) * (2*j).factorial

theorem dJ_pos (j : ℕ) : 0 < dJ j :=
  Nat.mul_pos (by positivity) (Nat.factorial_pos _)

theorem choose_pos (j : ℕ) : 0 < (2*j).choose j := Nat.choose_pos (by omega)

section Split
variable {K : Type*} [Field K] [CharZero K]

/-- Factorization with its oriented determinant. This includes the case
where the leading coefficient vanishes in the chosen basis. -/
theorem factor_form (a b c d δ : K) (h : δ^2 = (a+d)^2 - 4*(a*d-b*c)) :
    ∃ u v w z : K, (∀ x y, q a b c d x y = (u*x+v*y)*(w*x+z*y)) ∧
      (u*z-v*w)^2 = δ^2 := by
  by_cases hc : c = 0
  · subst c
    exact ⟨0,1,d-a,-b,by intros; unfold q; ring, by rw [h]; ring⟩
  refine ⟨1, (d-a-δ)/(2*c), c, (d-a+δ)/2, ?_, ?_⟩
  · intro x y
    unfold q
    field_simp
    linear_combination y^2 * h
  · congr 1
    field_simp
    ring

/-- In an algebraically closed extension of the local field the two
linear factors have alternating determinant with square exactly Δ. -/
theorem LocalAction.split_form {ℓ : ℕ} [Fact ℓ.Prime] [IsAlgClosed K]
    (A : LocalAction O ℓ) (ι : ℤ_[ℓ] →+* K) :
    ∃ u v w z : K, (∀ x y, q (ι A.a) (ι A.b) (ι A.c) (ι A.d) x y =
      (u*x+v*y)*(w*x+z*y)) ∧ (u*z-v*w)^2 = (O.disc : K) := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (O.disc : K) (by decide : 0 < 2)
  have hd : δ^2 = (ι A.a + ι A.d)^2 - 4*(ι A.a * ι A.d - ι A.b * ι A.c) := by
    rw [hδ, ← q_disc]
    simpa only [map_sub, map_pow, map_mul, map_ofNat, map_neg, map_intCast] using
      (congrArg ι A.discriminant).symm
  rw [← hδ]
  exact factor_form _ _ _ _ _ hd

/-- The full degree-one block on the 2j retained factors. -/
def full (j : ℕ) : Block (2*j) j :=
  ⟨(univ, ∅), by simp⟩

theorem full_half (j : ℕ) : (full j).half = j := by
  simp [full, Block.half, Block.odd]

theorem full_dual (j : ℕ) : (full j).dual rfl = full j := by
  apply Block.ext
  · rfl
  · simp [Block.pts, Block.dual, Block.odd, full]

def quotient (Z : ExteriorZero K (2*j) j) : K :=
  coefficient (Z (full j)) (fun _ => 1)

def liftLine (j : ℕ) (z : K) : ExteriorZero K (2*j) j :=
  Pi.single (full j) (symLift K (full j).odd (full j).half z)

def P (Z : ExteriorZero K (2*j) j) := liftLine j (quotient Z)

theorem quotient_lift (j : ℕ) (z : K) : quotient (liftLine j z) = z := by
  rw [quotient, liftLine, Pi.single_eq_same]
  exact quotient_section (full j).size z

theorem projector_idempotent (Z : ExteriorZero K (2*j) j) : P (P Z) = P Z := by
  simp only [P, quotient_lift]

omit [CharZero K] in
private theorem line_value (z : K) (B : Block (2*j) j) (h : B = full j)
    (A : Word B.odd B.half) : liftLine j z B A = z / ((2*j).choose j : K) := by
  subst B
  rw [liftLine, Pi.single_eq_same, symLift, (full j).size, full_half]

omit [CharZero K] in
theorem pair_line (Z : ExteriorZero K (2*j) j) (z : K) :
    middlePair rfl Z (liftLine j z) = quotient Z * z / ((2*j).choose j : K) := by
  unfold middlePair
  rw [sum_eq_single (full j)]
  · unfold blockPair
    trans ∑ A, Z (full j) A * (z / ((2*j).choose j : K))
    · apply sum_congr rfl
      intro A _
      exact congrArg (fun w : K => Z (full j) A * w)
        (line_value z _ (full_dual j) (opposite (full j).size A))
    rw [← sum_mul, ← mul_div_assoc]
    simp [quotient, coefficient]
  · intro B _ hB
    have hn : B.dual rfl ≠ full j := by
      intro h
      apply hB
      simpa only [Block.dual_dual, full_dual] using
        congrArg (fun C : Block (2*j) j => C.dual rfl) h
    rw [liftLine, Pi.single_eq_of_ne hn]
    exact sum_eq_zero fun _ _ => mul_zero _
  · simp

omit [CharZero K] in
theorem middle_comm (Z W : ExteriorZero K (2*j) j) :
    middlePair rfl Z W = middlePair rfl W Z := by
  let e : Equiv.Perm (Block (2*j) j) :=
    ⟨fun B => B.dual rfl, fun B => B.dual rfl,
      fun B => B.dual_dual rfl, fun B => B.dual_dual rfl⟩
  apply Fintype.sum_equiv e
  intro B
  change blockPair B.size (Z B) (W (B.dual rfl)) =
    blockPair (B.dual rfl).size (W (B.dual rfl)) (Z ((B.dual rfl).dual rfl))
  have hZ : ∀ C : Block (2*j) j,
      blockPair C.size (W C) (Z (C.dual rfl)) =
      blockPair (C.dual rfl).size (Z (C.dual rfl)) (W C) := by
    intro C
    let f : Equiv.Perm (Word C.odd C.half) :=
      ⟨opposite C.size, opposite C.size, opposite_twice C.size, opposite_twice C.size⟩
    apply Fintype.sum_equiv f
    intro A
    change W C A * Z (C.dual rfl) (opposite C.size A) =
      Z (C.dual rfl) (opposite C.size A) * W C (opposite C.size (opposite C.size A))
    rw [opposite_twice, mul_comm]
  have aux (u : Finset (Fin (2*j))) (h : Disjoint B.odd u ∧
      B.odd.card + 2*u.card = 2*j) (hu : u = B.pts) :
      Z ⟨(B.odd,u),h⟩ = Z B := by subst u; rfl
  have he : Z ((B.dual rfl).dual rfl) = Z B :=
    aux _ _ (congrArg Block.pts (B.dual_dual rfl))
  exact ((hZ (B.dual rfl)).trans
    (congrArg (fun w => blockPair B.size w (W (B.dual rfl))) he)).symm

omit [CharZero K] in
theorem projector_adjoint (Z W : ExteriorZero K (2*j) j) :
    middlePair rfl (P Z) W = middlePair rfl Z (P W) := by
  rw [middle_comm, P, P, pair_line, pair_line, mul_comm]

/-- The graph tensor really is the pure construction of ET_A2. Its
evaluation agrees with the unaveraged quotient, including the normalization. -/
theorem graph_pure {δ : K} (hδ : δ ≠ 0) (j : ℕ) :
    ∃ Y : V K (2*j) j j, vector Y = liftLine j (δ^j) ∧ Y ≠ 0 ∧
      quotient (vector Y) = δ^j ∧
      (∀ k : ℕ, k ≠ j → ∀ W : V K (2*j) j k, middlePair rfl (vector W) (vector Y) = 0) ∧
      ∃ W : V K (2*j) j j, middlePair rfl (vector Y) (vector W) ≠ 0 := by
  have hj : j ≤ (full j).half := (full_half j).ge
  have hd : Diagram (full j).odd ((full j).half-j) (fun _ => (1 : K)) := by
    rw [full_half, Nat.sub_self]
    exact Diagram.sym _
  obtain ⟨Y,hY,ho,hn,_⟩ := construct_pure (full j) hj hd hδ
  refine ⟨Y,?_,hn,?_,fun _ hk W => middle_pairing_orthogonality rfl hk W Y,
    middle_pairing_nondegenerate rfl Y hn⟩
  · funext B
    by_cases h : B = full j
    · subst B
      rw [hY]
      funext A
      rw [line_value _ _ rfl]
      simp [construct, ET_A2.restrict]
    · rw [ho _ h, liftLine, Pi.single_eq_of_ne h]
  · rw [quotient, hY, construct_coefficient (full j).size hj hd, full_half, Nat.sub_self,
      pow_zero, one_mul]

theorem graph_pair {δ : K} (hδ : δ^2 = (O.disc : K)) (j : ℕ) :
    middlePair rfl (liftLine j (δ^j)) (liftLine j (δ^j)) =
      (O.disc : K)^j / ((2*j).choose j : K) := by
  rw [pair_line, quotient_lift, ← mul_pow, ← sq, hδ]

end Split

/-- Rational self-intersection of the projected product of graphs. -/
def graphSquare (O : ImaginaryOrder) (j : ℕ) : ℚ :=
  (O.disc : ℚ)^j / ((2*j).choose j : ℚ)

theorem disc_ne (O : ImaginaryOrder) : O.disc ≠ 0 :=
  (show O.disc < 0 from O.negative).ne

theorem graphSquare_ne (O : ImaginaryOrder) (j : ℕ) : graphSquare O j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (disc_ne O)))
    (Nat.cast_ne_zero.mpr (choose_pos j).ne')

theorem graph_abs (O : ImaginaryOrder) (j : ℕ) :
    |graphSquare O j| = |(O.disc : ℚ)|^j / ((2*j).choose j : ℚ) := by
  rw [graphSquare, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg ((2*j).choose j) : (0 : ℚ) ≤ _)]

/-- No restrictions on the primes dividing the averaging denominator. -/
theorem denominator_square {β : ℚ} (hp : p.Prime) (hd : ¬(p : ℤ) ∣ O.disc)
    (hl : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → IntegralAt ℓ β)
    (n : ℤ) (hn : (dJ j : ℚ) * (β^2 * graphSquare O j) = n) :
    ∃ k : ℤ, (k : ℚ) = (dJ j : ℚ) * β^2 := by
  apply global_integral
  intro ℓ hℓ
  by_cases h : ℓ = p
  · subst ℓ
    have hΔ : ¬(p : ℤ) ∣ O.disc^j :=
      fun hh => hd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hh)
    apply integral_cancel hΔ (n * ((2*j).choose j : ℤ))
    push_cast
    rw [← hn, graphSquare]
    have hb : ((2*j).choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (choose_pos j).ne'
    field_simp
  · exact integral_mul_sq (hl ℓ h) _

theorem lower_of_integral {β : ℚ} (hβ : β ≠ 0)
    (hi : ∃ k : ℤ, (k : ℚ) = (dJ j : ℚ) * β^2) (O : ImaginaryOrder) :
    |(O.disc : ℚ)|^j / ((dJ j : ℚ) * (2*j).choose j) ≤ |β^2 * graphSquare O j| := by
  obtain ⟨k,hk⟩ := hi
  have hd : (0 : ℚ) < dJ j := by exact_mod_cast dJ_pos j
  have hb : (0 : ℚ) < (2*j).choose j := by exact_mod_cast choose_pos j
  have hk' : (0 : ℚ) < k := hk.symm ▸ mul_pos hd (sq_pos_of_ne_zero hβ)
  have hk1 : (1 : ℚ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk'
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [hk] at hk1
  rw [abs_mul, graph_abs, abs_of_nonneg (sq_nonneg β), ← mul_div_assoc]
  rw [div_le_div_iff₀ (mul_pos hd hb) hb]
  calc
    _ ≤ (dJ j : ℚ) * β^2 * (|(O.disc : ℚ)|^j * (2*j).choose j) :=
      le_mul_of_one_le_left (by positivity) hk1
    _ = _ := by ring

section Middle
variable {K : Type*} [Field K] [CharZero K]

/-- A rational mixed intersection determines the scalar on the split line.
The equality for Z is obtained from the unaveraged symmetric quotient. -/
theorem ratio_formula {δ : K} (hδ : δ^2 = (O.disc : K))
    (Z : ExteriorZero K (2*j) j) (T : ℚ)
    (hT : middlePair rfl Z (liftLine j (δ^j)) = (T : K)) :
    let β := T / graphSquare O j
    quotient Z = (β : K) * δ^j ∧
    middlePair rfl Z (P Z) = ((β^2 * graphSquare O j : ℚ) : K) := by
  have hd : δ ≠ 0 := by
    intro he
    apply (Int.cast_ne_zero.mpr (disc_ne O) : (O.disc : K) ≠ 0)
    rw [← hδ, he]; norm_num
  have hb : ((2*j).choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (choose_pos j).ne'
  have hG : (graphSquare O j : K) = δ^j * δ^j / ((2*j).choose j : K) := by
    rw [← mul_pow, ← sq, hδ, graphSquare]
    push_cast
    rfl
  dsimp only
  have hq : quotient Z = ((T / graphSquare O j : ℚ) : K) * δ^j := by
    rw [Rat.cast_div, hG, ← hT, pair_line]
    field_simp
  refine ⟨hq, ?_⟩
  rw [P, pair_line, hq, Rat.cast_mul, Rat.cast_pow, hG]
  ring

omit [CharZero K] in
/-- The constant lift as a vector equality, not just equality of pairings. -/
theorem projected_ratio (Z : ExteriorZero K (2*j) j) {b c : K}
    (h : quotient Z = b*c) : P Z = b • liftLine j c := by
  funext B
  by_cases e : B = full j
  · subst B
    funext A
    rw [P, line_value _ _ rfl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      line_value _ _ rfl, h, mul_div_assoc]
  · simp [P, liftLine, Pi.single_eq_of_ne e]

end Middle

/-! ## Integral Künneth tensors before rational averaging -/

section SymmetricQuotient
open MvPolynomial

abbrev Letters (j : ℕ) := Fin (2*j) → Fin 2

/-- Multiply the slots, after a permutation, in the ordinary symmetric algebra. -/
def wordQuotient {R : Type*} [CommRing R] (w : Letters j → R)
    (σ : Equiv.Perm (Fin (2*j))) : MvPolynomial (Fin 2) R :=
  ∑ A, C (w A) * ∏ i, X (A (σ i))

theorem permuted_quotient {R : Type*} [CommRing R] (w : Letters j → R)
    (σ : Equiv.Perm (Fin (2*j))) :
    wordQuotient w σ = wordQuotient w 1 := by
  apply sum_congr rfl
  intro A _
  exact congrArg (fun u => C (w A) * u)
    (Equiv.prod_comp σ (fun i => (X (A i) : MvPolynomial (Fin 2) R)))

/-- Only the average is taken over the fraction field. -/
def averageQuotient {ℓ : ℕ} [Fact ℓ.Prime] (w : Letters j → ℤ_[ℓ]) :
    MvPolynomial (Fin 2) ℚ_[ℓ] :=
  C (((2*j).factorial : ℚ_[ℓ])⁻¹) *
    ∑ σ : Equiv.Perm (Fin (2*j)), wordQuotient (fun A => (w A : ℚ_[ℓ])) σ

theorem average_quotient_integral {ℓ : ℕ} [Fact ℓ.Prime] (w : Letters j → ℤ_[ℓ]) :
    averageQuotient w = MvPolynomial.map PadicInt.Coe.ringHom (wordQuotient w 1) := by
  have h : (∑ σ : Equiv.Perm (Fin (2*j)), wordQuotient (fun A => (w A : ℚ_[ℓ])) σ) =
      ∑ _σ : Equiv.Perm (Fin (2*j)), wordQuotient (fun A => (w A : ℚ_[ℓ])) 1 :=
    sum_congr rfl fun σ _ => permuted_quotient _ σ
  have hn : ((2*j).factorial : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [averageQuotient, h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  simp only [wordQuotient, map_sum, map_mul, MvPolynomial.map_C, map_prod, MvPolynomial.map_X]
  rfl

end SymmetricQuotient

/-- Intrinsic local test. We only need one integral lattice at each auxiliary
prime, and the resulting scalar is then integral in every choice of basis. -/
def IntegralQuotients (O : ImaginaryOrder) (p j : ℕ) (β : ℚ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∃ (A : LocalAction O ℓ) (w : Letters j → ℤ_[ℓ]),
    averageQuotient w = MvPolynomial.C (β : ℚ_[ℓ]) *
      MvPolynomial.map PadicInt.Coe.ringHom (A.poly^j)

theorem localImage_iff {ℓ : ℕ} [Fact ℓ.Prime] (A : LocalAction O ℓ) (β : ℚ) :
    LocalImage A j β ↔ IntegralAt ℓ β := by
  refine ⟨local_integral, ?_⟩
  rintro ⟨u,hu⟩
  refine ⟨MvPolynomial.C u * A.poly^j, ?_⟩
  rw [map_mul, MvPolynomial.map_C, ← hu]
  rfl

/-- Section 6. The geometric inputs are the mixed intersection T, the
integral symmetric quotients, and the integral numerator of the signed
projector intersection. Section 7 constructs the last of these numerators.
The splitting field need not be ordered. -/
theorem section_6_primitive_form {K : Type*} [Field K] [CharZero K]
    (hp : p.Prime) (hr : 0 < r) {a : ℤ}
    (hdiv : O.disc ∣ a^2 - 4*(p : ℤ)^r) (ha : ¬(p : ℤ) ∣ a)
    {δ : K} (hδ : δ^2 = (O.disc : K)) (Z : ExteriorZero K (2*j) j)
    (hZ : quotient Z ≠ 0) (T : ℚ)
    (hT : middlePair rfl Z (liftLine j (δ^j)) = (T : K))
    (hl : IntegralQuotients O p j (T / graphSquare O j))
    (n : ℤ) (hn : (dJ j : K) * middlePair rfl Z (P Z) = n) :
    let β := T / graphSquare O j
    (¬(p : ℤ) ∣ O.disc) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → IntegralAt ℓ β ∧
      ∀ A : LocalAction O ℓ,
        (A.d-A.a)^2 - 4*A.c*(-A.b) = (O.disc : ℤ_[ℓ]) ∧
        MvPolynomial.map PadicInt.toZMod A.poly ≠ 0 ∧
        MvPolynomial.map PadicInt.toZMod (A.poly^j) ≠ 0 ∧
        (∃ e : ℤ_[ℓ], IsUnit e ∧ ∀ z : ℤ_[ℓ], (∃ x y, A.form x y = z) ↔
          ∃ s u : ℤ_[ℓ], e * (s^2 + (O.t : ℤ_[ℓ])*s*u + (O.N : ℤ_[ℓ])*u^2) = z)) ∧
    β ≠ 0 ∧ (∃ k : ℤ, (k : ℚ) = (dJ j : ℚ)*β^2) ∧
    (∃ Y : V K (2*j) j j, vector Y = liftLine j (δ^j) ∧ Y ≠ 0 ∧
      P Z = (β : K) • vector Y ∧
      middlePair rfl (vector Y) (vector Y) = (graphSquare O j : K)) ∧
    |graphSquare O j| = |(O.disc : ℚ)|^j / ((2*j).choose j : ℚ) ∧
    middlePair rfl Z (P Z) = ((β^2 * graphSquare O j : ℚ) : K) ∧
    |(O.disc : ℚ)|^j / ((dJ j : ℚ) * (2*j).choose j) ≤ |β^2 * graphSquare O j| := by
  let β := T / graphSquare O j
  have hd := ord_disc_coprime_prime_power hp hr hdiv ha
  have hloc (ℓ : ℕ) [Fact ℓ.Prime] (hne : ℓ ≠ p) : IntegralAt ℓ β := by
    obtain ⟨A,w,hw⟩ := hl ℓ hne
    rw [average_quotient_integral] at hw
    exact local_integral (A := A) (j := j) ⟨_,hw⟩
  obtain ⟨hq,he⟩ := ratio_formula hδ Z T hT
  have hβ : β ≠ 0 := by
    intro h
    apply hZ
    rw [hq, show T / graphSquare O j = 0 from h, Rat.cast_zero, zero_mul]
  have hnat : (dJ j : ℚ) * (β^2 * graphSquare O j) = n := by
    apply Rat.cast_injective (α := K)
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, ← hn, he]
  have hi := denominator_square hp hd hloc n hnat
  refine ⟨hd, fun ℓ _ hne => ⟨hloc ℓ hne,
    fun A => ⟨A.discriminant, by simpa only [pow_one] using A.primitive_power 1,
      A.primitive_power j, A.norm_representation⟩⟩,
    hβ, hi, ?_, graph_abs O j, he, lower_of_integral hβ hi O⟩
  have hδ0 : δ ≠ 0 := by
    intro h
    apply (Int.cast_ne_zero.mpr (disc_ne O) : (O.disc : K) ≠ 0)
    rw [← hδ, h]; norm_num
  obtain ⟨Y,hY,hnY,_⟩ := graph_pure hδ0 j
  refine ⟨Y,hY,hnY,by rw [hY]; exact projected_ratio Z hq, ?_⟩
  rw [hY, graph_pair hδ, graphSquare]
  push_cast
  rfl

/-! ## Section 7. Positive mixed intersections and the signed expansion -/

/-- Numerical input on U × V. The kth entry is the mixed intersection of
2j-k difference pullbacks with k addition pullbacks. Both are nef. Their
sum is twice the sum of the two projection pullbacks, whose only nonzero
top mixed term has bidegree (j,j). The degree of a nondominating map is 0. -/
def MixedDegrees (j u v I : ℕ) : Prop :=
  ∃ m : ℕ → ℕ, m 0 = (2*j).factorial * I ∧
    (∑ k ∈ range (2*j+1), (2*j).choose k * m k) =
      2^(2*j) * ∑ k ∈ range (2*j+1), (2*j).choose k * (if k = j then u*v else 0)


/-- Numerical intersection ring on U × V. The map deg takes the degree
of the top component. The divisor identity, positivity of mixed products
and the two elementary degree computations are the geometric data. -/
structure TopProducts (j u v I : ℕ) where
  R : Type
  [ring : CommRing R]
  deg : R →+ ℤ
  add : R
  diff : R
  left : R
  right : R
  square : add + diff = 2 * (left + right)
  nef : ∀ k ≤ 2*j, 0 ≤ deg (add^k * diff^(2*j-k))
  difference : deg (diff^(2*j)) = ((2*j).factorial : ℤ) * I
  product : ∀ k ≤ 2*j, deg (left^k * right^(2*j-k)) =
    if k = j then (u : ℤ)*v else 0

private theorem degree_binomial {R : Type} [CommRing R] (f : R →+ ℤ) (x y : R) (n : ℕ) :
    f ((x+y)^n) = ∑ k ∈ range (n+1), (n.choose k : ℤ) * f (x^k*y^(n-k)) := by
  rw [add_pow, map_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_comm _ (n.choose k : R), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem TopProducts.expand {u v I : ℕ} (H : TopProducts j u v I) : MixedDegrees j u v I := by
  let _ := H.ring
  let m (k : ℕ) := (H.deg (H.add^k * H.diff^(2*j-k))).toNat
  have hm (k : ℕ) (hk : k ≤ 2*j) :
      (m k : ℤ) = H.deg (H.add^k * H.diff^(2*j-k)) := Int.toNat_of_nonneg (H.nef k hk)
  refine ⟨m, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    rw [hm 0 (Nat.zero_le _), pow_zero, one_mul, Nat.sub_zero, H.difference, Nat.cast_mul]
  apply Int.ofNat_inj.mp
  push_cast
  calc
    _ = H.deg ((H.add + H.diff)^(2*j)) := by
      rw [degree_binomial]
      apply sum_congr rfl
      intro k hk
      rw [hm k (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = (2 : ℤ)^(2*j) * H.deg ((H.left + H.right)^(2*j)) := by
      rw [H.square, mul_pow]
      simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using
        map_nsmul H.deg (2^(2*j)) ((H.left + H.right)^(2*j))
    _ = _ := by
      rw [degree_binomial]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [H.product k (Nat.le_of_lt_succ (mem_range.mp hk))]

def intersectionFactor (j : ℕ) : ℚ :=
  2^(2*j) * ((2*j).choose j : ℚ) / (2*j).factorial

theorem intersectionFactor_pos (j : ℕ) : 0 < intersectionFactor j := by
  have := choose_pos j
  unfold intersectionFactor
  positivity

theorem effective_intersection {u v I : ℕ} (h : MixedDegrees j u v I) :
    0 ≤ (I : ℚ) ∧ (I : ℚ) ≤ intersectionFactor j * u * v := by
  obtain ⟨m,hm,he⟩ := h
  have hb := single_le_sum (f := fun k => (2*j).choose k * m k)
    (fun _ _ => Nat.zero_le _) (show 0 ∈ range (2*j+1) by simp)
  rw [he, Nat.choose_zero_right, one_mul, hm] at hb
  have hj : j ∈ range (2*j+1) := mem_range.mpr (by omega)
  simp only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left hj] at hb
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [intersectionFactor, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm (I : ℚ)]
  convert (show (((2*j).factorial : ℚ) * I) ≤
    2^(2*j) * (((2*j).choose j : ℚ) * (u*v)) by exact_mod_cast hb) using 1
  ring

/-- Inverting a subset of the 2t contracted factors. -/
abbrev Choices (t : ℕ) := Fin (2*t) → Bool

/-- The two copies of Z, the inversions on the retained slots, and the
signed permutation in P. -/
abbrev Summand (j t : ℕ) :=
  (Choices t × Choices t) × (Choices j × Equiv.Perm (Fin (2*j)))

def invSign {t : ℕ} (f : Choices t) : ℤˣ :=
  (-1) ^ (univ.filter (fun i => f i = true)).card

def summandSign (s : Summand j t) : ℤˣ :=
  invSign s.1.1 * invSign s.1.2 * invSign s.2.1 * Equiv.Perm.sign s.2.2

theorem summand_count (j t : ℕ) :
    Fintype.card (Summand j t) = (2^(2*t) * 2^(2*t)) * dJ j := by
  simp [Summand, Choices, Fintype.card_perm, dJ]

/-- Per-term data after taking the general fibre in §5. Each of the t
difference divisors costs a factor 2. Multiplicities are included in deg. -/
structure Expansion (j t D : ℕ) where
  deg : Choices t → ℕ
  cut : ∀ i, deg i ≤ 2^t * D
  intersection : Summand j t → ℕ
  products : ∀ s, TopProducts j (deg s.1.1) (deg s.1.2) (intersection s)

namespace Expansion
variable {D : ℕ} (E : Expansion j t D)

def term (s : Summand j t) : ℤ := (summandSign s : ℤ) * E.intersection s

def numerator : ℤ := ∑ s, E.term s

def pairing : ℚ := (E.numerator : ℚ) / dJ j

theorem clear_pairing : (dJ j : ℚ) * E.pairing = E.numerator :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (dJ_pos j).ne')

theorem term_bound (s : Summand j t) :
    |(E.term s : ℚ)| ≤ intersectionFactor j * ((2 : ℚ)^t * D)^2 := by
  have hsign : |((summandSign s : ℤ) : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (summandSign s) with h|h <;> rw [h] <;> norm_num
  rw [term, Int.cast_mul, abs_mul, hsign, one_mul, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hc (i : Choices t) : (E.deg i : ℚ) ≤ 2^t * D := by exact_mod_cast E.cut i
  apply (effective_intersection (E.products s).expand).2.trans
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hc _) (hc _) (Nat.cast_nonneg _) (by positivity))
    (intersectionFactor_pos j).le

/-- The projector average cancels exactly. The two factors 2^(2t)
from inversion choices and the squared cost 2^t from the fibres give 2^(6t). -/
theorem upper :
    |E.pairing| ≤ intersectionFactor j * 2^(6*t) * (D : ℚ)^2 := by
  have hd : (0 : ℚ) < dJ j := by exact_mod_cast dJ_pos j
  rw [pairing, abs_div, abs_of_pos hd, div_le_iff₀ hd, numerator, Int.cast_sum]
  calc
    _ ≤ ∑ s, |(E.term s : ℚ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Summand j t, intersectionFactor j * ((2 : ℚ)^t*D)^2 :=
      sum_le_sum fun s _ => E.term_bound s
    _ = _ := by
      rw [sum_const, card_univ, summand_count, nsmul_eq_mul]
      push_cast
      rw [show 6*t = 2*t+2*t+(t+t) by omega, pow_add, pow_add, pow_add]
      ring

end Expansion

section Detection
variable {K : Type*} [Field K] [CharZero K] {D m b : ℕ}

/-- The arithmetic data at a contraction of value z. The geometric
identities identify both intersection computations with the *same*
retained class Z. No bound on their ratio or on the signed sum is assumed. -/
structure Extraction (O : ImaginaryOrder) (p j t D : ℕ) (z : K) where
  δ : K
  split : δ^2 = (O.disc : K)
  Z : ExteriorZero K (2*j) j
  sign : ℤˣ
  fibre : quotient Z = ((sign : ℤ) : K) * 2^(2*t) * z
  T : ℚ
  mixedGraph : middlePair rfl Z (liftLine j (δ^j)) = (T : K)
  localClasses : IntegralQuotients O p j (T / graphSquare O j)
  terms : Expansion j t D
  compare : middlePair rfl Z (P Z) = (terms.pairing : K)

/-- The exact inequality on page 5. The factorial in the upper bound is
in the denominator. The power 6t comes from the signed fibre expansion. -/
theorem section_7_arithmetic_bound
    (hp : p.Prime) (hr : 0 < r) {a : ℤ}
    (hdiv : O.disc ∣ a^2 - 4*(p : ℤ)^r) (ha : ¬(p : ℤ) ∣ a)
    {z : K} (hz : z ≠ 0) (E : Extraction O p j t D z) :
    |(O.disc : ℚ)|^j / ((dJ j : ℚ) * (2*j).choose j) ≤ |E.terms.pairing| ∧
    |E.terms.pairing| ≤
      2^(2*j) * ((2*j).choose j : ℚ) / (2*j).factorial * 2^(6*t) * (D : ℚ)^2 := by
  have hs : ((E.sign : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr E.sign.ne_zero
  have hZ : quotient E.Z ≠ 0 := by
    rw [E.fibre]
    exact mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ (by norm_num))) hz
  have hn : (dJ j : K) * middlePair rfl E.Z (P E.Z) = E.terms.numerator := by
    rw [E.compare]
    exact_mod_cast E.terms.clear_pairing
  obtain ⟨_,_,_,_,_,_,he,hlo⟩ := section_6_primitive_form hp hr hdiv ha
    E.split E.Z hZ E.T E.mixedGraph E.localClasses E.terms.numerator hn
  have heq := Rat.cast_injective (α := K) (E.compare.symm.trans he)
  exact ⟨heq.symm ▸ hlo, E.terms.upper⟩

/-- Clearing both denominators cancels (2j)! and gives a square.
This integral version is convenient for taking a uniform cutoff. -/
theorem squared_bound
    (hp : p.Prime) (hr : 0 < r) {a : ℤ}
    (hdiv : O.disc ∣ a^2 - 4*(p : ℤ)^r) (ha : ¬(p : ℤ) ∣ a)
    {z : K} (hz : z ≠ 0) (E : Extraction O p j t D z) :
    O.disc.natAbs^j ≤ (2^(2*j) * (2*j).choose j * 2^(3*t) * D)^2 := by
  obtain ⟨hl,hu⟩ := section_7_arithmetic_bound hp hr hdiv ha hz E
  have hd : (0 : ℚ) < dJ j := by exact_mod_cast dJ_pos j
  have hb : (0 : ℚ) < (2*j).choose j := by exact_mod_cast choose_pos j
  have hf : (0 : ℚ) < (2*j).factorial := by positivity
  have h := (div_le_iff₀ (mul_pos hd hb)).mp (hl.trans hu)
  have hq : |(O.disc : ℚ)|^j ≤
      ((2 : ℚ)^(2*j) * (2*j).choose j * 2^(3*t) * D)^2 := by
    apply h.trans
    rw [dJ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show 6*t = 3*t+3*t by omega, pow_add]
    field_simp
    exact le_of_eq (by ring)
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hq
  exact_mod_cast hq

/-- A single constant works for all positive layers and all contraction
patterns of a fixed codimension b, since j+t is at most b. -/
def scale (b : ℕ) : ℕ :=
  1 + ∑ i ∈ range (b+1), ∑ k ∈ range (b+1), 2^(2*i) * (2*i).choose i * 2^(3*k)

theorem scale_gt (h : j+t ≤ b) :
    2^(2*j) * (2*j).choose j * 2^(3*t) < scale b := by
  have hj : j ∈ range (b+1) := mem_range.mpr (by omega)
  have ht : t ∈ range (b+1) := mem_range.mpr (by omega)
  rw [scale, Nat.add_comm, Nat.lt_succ_iff]
  exact (single_le_sum (f := fun k => 2^(2*j) * (2*j).choose j * 2^(3*k))
    (fun _ _ => Nat.zero_le _) ht).trans (single_le_sum (f := fun i =>
      ∑ k ∈ range (b+1), 2^(2*i) * (2*i).choose i * 2^(3*k))
        (fun _ _ => Nat.zero_le _) hj)

/-- The geometric input for the cutoff corollary only has to supply
extractions for diagrams actually detected by X. -/
def HasExtractions (O : ImaginaryOrder) (p D : ℕ) (X : ExteriorZero K m b) : Prop :=
  ∀ (k : Fin (b+1)), 0 < k.val → ∀ B : Block m b, k.val ≤ B.half →
    ∀ d, Diagram B.odd (B.half-k.val) d → coefficient (X B) d ≠ 0 →
      Nonempty (Extraction O p k.val (B.half-k.val) D (coefficient (X B) d))

theorem cutoff_mem
    (hp : p.Prime) (hr : 0 < r) {a : ℤ}
    (hdiv : O.disc ∣ a^2 - 4*(p : ℤ)^r) (ha : ¬(p : ℤ) ∣ a)
    {X : ExteriorZero K m b} (hX : HasExtractions O p D X)
    (hD : (scale b * D)^2 ≤ O.disc.natAbs^(j+1)) :
    X ∈ Vle K m b j := by
  rw [mem_Vle_iff]
  intro k hk
  by_contra hn
  obtain ⟨B,hb,d,hd,hc⟩ := (component_detected_iff X k).mp hn
  obtain ⟨E⟩ := hX k (by omega) B hb d hd hc
  have h := squared_bound hp hr hdiv ha hc E
  have hpos : 0 < O.disc.natAbs := Int.natAbs_pos.mpr (disc_ne O)
  have hDpos : 0 < D := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero, zero_pow (by decide : 2 ≠ 0)] at h
    exact (pow_pos hpos k.val).not_ge h
  have ht : k.val + (B.half-k.val) ≤ b := by have := B.degree; omega
  have hlt := Nat.mul_lt_mul_of_pos_right (scale_gt ht) hDpos
  have hpow := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  exact (h.trans_lt hpow).not_ge (hD.trans (Nat.pow_le_pow_right hpos hk))

end Detection

/-- The real cutoff in §7, including passage to the span. -/
theorem cutoff_span {K : Type*} [Field K] [CharZero K] {m b : ℕ}
    (hp : p.Prime) (hr : 0 < r) {a : ℤ}
    (hdiv : O.disc ∣ a^2 - 4*(p : ℤ)^r) (ha : ¬(p : ℤ) ∣ a) (j : ℕ) :
    Submodule.span K {X : ExteriorZero K m b | ∃ D : ℕ, HasExtractions O p D X ∧
      (D : ℝ) ≤ Real.sqrt ((O.disc.natAbs : ℝ)^(j+1)) / scale b} ≤ Vle K m b j := by
  apply Submodule.span_le.mpr
  rintro X ⟨D,hX,hD⟩
  apply cutoff_mem hp hr hdiv ha hX
  have hs : 0 < (scale b : ℝ) := by unfold scale; positivity
  rw [le_div_iff₀ hs, mul_comm] at hD
  have hh := pow_le_pow_left₀ (by positivity) hD 2
  rw [Real.sq_sqrt (by positivity)] at hh
  exact_mod_cast hh

/-! ## Middle intersection ranks at the cutoffs -/

open Module

theorem cumulative_perfect {K : Type*} [Field K] [CharZero K] {m b : ℕ}
    (hm : m = 2*b) {X : ExteriorZero K m b} (hx : X ∈ Vle K m b j) (hn : X ≠ 0) :
    ∃ W ∈ Vle K m b j, middlePair hm X W ≠ 0 := by
  obtain ⟨x,rfl⟩ := hx
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (by rw [show x = 0 from funext h, map_zero])
  obtain ⟨i,hi⟩ := h
  obtain ⟨w,hw⟩ := middle_pairing_nondegenerate hm (x i) hi
  refine ⟨vector w, (mem_Vle_iff _ _).mpr (fun k hk => pure_component w k (by omega)), ?_⟩
  change middlePair hm (∑ l, vector (x l)) (vector w) ≠ 0
  have he : middlePair hm (∑ l, vector (x l)) (vector w) =
      ∑ l, middlePair hm (vector (x l)) (vector w) := by
    simp only [middlePair, blockPair, Finset.sum_apply, sum_mul]
    refine Eq.trans ?_ (Finset.sum_comm).symm
    apply sum_congr rfl
    intro B _
    exact Finset.sum_comm
  rw [he, sum_eq_single i]
  · exact hw
  · intro l _ hne
    exact middle_pairing_orthogonality hm (fun h => hne (Fin.ext h)) (x l) w
  · simp

/-- On these spaces the preceding nondegeneracy makes dimension the
intersection rank. This also checks the middle rows of the table. -/
theorem middle_dimensions (K : Type*) [Field K] [CharZero K] :
    (∀ b j, finrank K (Vle K (2*b) b j) = u (2*b) b 0 - u (2*b) b (j+1)) ∧
    (finrank K (Vle K 2 1 0), finrank K (Vle K 2 1 1)) = (3,4) ∧
    (finrank K (Vle K 4 2 0), finrank K (Vle K 4 2 1), finrank K (Vle K 4 2 2)) =
      (20,35,36) ∧
    (finrank K (Vle K 6 3 0), finrank K (Vle K 6 3 1), finrank K (Vle K 6 3 2),
      finrank K (Vle K 6 3 3)) = (175,364,399,400) := by
  obtain ⟨h₂,_,_,h₄,h₆⟩ := dimension_table K
  refine ⟨fun b j => cumulative_dimension K (2*b) b j, ?_⟩
  simpa only [cumulative_dimension, through_eq] using And.intro h₂ (And.intro h₄ h₆)

end Proofs.EllipticThresholds.ET_A3
