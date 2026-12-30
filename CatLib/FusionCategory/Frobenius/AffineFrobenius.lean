/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:59:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineSpecialization
public import CatLib.FusionCategory.Frobenius.AffinePoints

/-! # Frobenius classes on a principal open

Realize arithmetic Frobenius at a point by a Galois element acting
by the residue field cardinality on the chosen lift. The inverse of
this element gives the geometric Frobenius used in the point lists.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R A F K L : Type} [CommRing R] [Group A]
  {P : NormalExtension R} {D : R} {π : P.G →* A}
  [Field F] [Finite F] {x : R →+* F}

/-- A representative of arithmetic Frobenius before taking the quotient. -/
structure PointLift (P : NormalExtension R) (x : R →+* F) where
  point : P.S →+* AlgebraicClosure F
  above : ∀ r, point (algebraMap R _ r) = algebraMap F _ (x r)
  g : P.G
  fr : ∀ s, point (g • s) = (point s) ^ Nat.card F

def atPoint (P : NormalExtension R) (x : R →+* F) : PointLift P x := by
  let := Fintype.ofFinite F
  let f := FiniteField.frobeniusAlgHom F (AlgebraicClosure F)
  let i := (algebraMap F (AlgebraicClosure F)).comp x
  let y := (P.extend_point i).choose
  have u : ∀ r, y (algebraMap R _ r) = i r := (P.extend_point i).choose_spec
  have e := P.transitive (f.toRingHom.comp y) y (by
    intro r
    rw [RingHom.comp_apply,u]
    exact f.commutes (x r))
  refine ⟨y,u,e.choose,fun s => ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact e.choose_spec s

omit [Finite F] in
theorem PointLift.power (Y : PointLift P x) (m : ℕ) (s : P.S) :
    Y.point ((Y.g^m) • s) = Y.point s ^ (Nat.card F ^ m) := by
  induction m with
  | zero => rw [pow_zero,one_smul,pow_zero,pow_one]
  | succ m ih => rw [pow_succ',mul_smul,Y.fr,ih,← pow_mul,pow_succ]

omit [Finite F] in
/-- The formula characterizing a point class is valid with values in
any field. This permits its use in a residue field of a valuation. -/
theorem Unramified.frob_class (h : P.Unramified D π) (nz : x D ≠ 0)
    (Y : PointLift P x) {L : Type} [Field L] (i : F →+* L) (y : P.S →+* L)
    (e : ∀ r, y (algebraMap R _ r) = i (x r))
    {m : ℕ} {b : P.G} (fr : ∀ s, y (b • s) = y s ^ (Nat.card F ^ m)) :
    IsConj (π b)⁻¹ ((π Y.g)⁻¹ ^ m) := by
  let j := algebraMap L (AlgebraicClosure L)
  let := (j.comp i).toAlgebra
  let v : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let y' := j.comp y
  let z := v.toRingHom.comp Y.point
  obtain ⟨a,ha⟩ := P.transitive z y' (by
    intro r
    simp only [z,y',RingHom.comp_apply,Y.above,e]
    exact v.commutes _)
  have f (s : P.S) : y' (b • s) = y' s ^ (Nat.card F ^ m) := by
    rw [show y' = j.comp y from rfl,RingHom.comp_apply,RingHom.comp_apply,fr,map_pow]
  have g (s : P.S) : z ((Y.g^m) • s) = z s ^ (Nat.card F ^ m) := by
    simp only [z,RingHom.comp_apply,Y.power,map_pow]
  have n : y' (algebraMap R _ D) ≠ 0 := by
    rw [show y' = j.comp y from rfl,RingHom.comp_apply,e]
    exact (map_ne_zero_iff _ j.injective).mpr ((map_ne_zero_iff _ i.injective).mpr nz)
  have u : π (b*a) = π (a*Y.g^m) :=
    h.eq n fun s => by rw [mul_smul,mul_smul,f,ha,ha,g]
  rw [map_mul,map_mul,map_pow] at u
  refine isConj_iff.mpr ⟨(π a)⁻¹,?_⟩
  rw [inv_inv,inv_pow,← inv_inj,inv_inv,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,
    u,inv_mul_cancel_left]

section Points
variable {k J : Type} [Field k] [Finite k] {t : ℕ} [Fact t.Prime] [CharP k t]
  {Z : MvPolynomial J k} {M : NormalExtension (MvPolynomial J k)} {f : M.G →* A}

def evalPoint {n : ℕ+} (w : Point Z t n) : MvPolynomial J k →+* Ext k t n :=
  (MvPolynomial.aeval w.val).toRingHom

/-- The canonical point classes of an unramified quotient. -/
def Unramified.classes (h : M.Unramified Z f) (t : ℕ) [Fact t.Prime] [CharP k t] :
    Classes Z t A where
  frob _ w := (f (M.atPoint (evalPoint w)).g)⁻¹
  powers n m w u := by
    let Y := M.atPoint (evalPoint (change w u))
    let i := (algebraMap (Ext k t (n*m)) (AlgebraicClosure (Ext k t (n*m)))).comp u.toRingHom
    refine h.frob_class (x := evalPoint w) w.property (M.atPoint _) i Y.point ?_ ?_
    · intro r
      rw [Y.above]
      exact congrArg (algebraMap (Ext k t (n*m)) (AlgebraicClosure (Ext k t (n*m))))
        (DFunLike.congr_fun (MvPolynomial.comp_aeval w.val u).symm r)
    intro s
    change Y.point (Y.g • s) = _
    rw [Y.fr,FiniteField.natCard_extension,FiniteField.natCard_extension]
    exact congrArg (fun a : ℕ => Y.point s ^ a) (pow_mul _ n.val m.val)

theorem Unramified.class_at (h : M.Unramified Z f) {n : ℕ+} (w : Point Z t n)
    {L : Type} [Field L] (i : Ext k t n →+* L) (y : M.S →+* L)
    (e : ∀ r, y (algebraMap _ _ r) = i (evalPoint w r))
    {b : M.G} (fr : ∀ s, y (b • s) = y s ^ (Nat.card k ^ n.val)) :
    IsConj (f b)⁻¹ ((h.classes t).frob n w) := by
  have a := h.frob_class (m := 1) (x := evalPoint w) w.property (M.atPoint _) i y e
    (b := b) (fun s => by rw [pow_one,FiniteField.natCard_extension]; exact fr s)
  rwa [pow_one] at a

end Points
end NormalExtension

end CatLib.Frobenius.External.Companion.Affine
