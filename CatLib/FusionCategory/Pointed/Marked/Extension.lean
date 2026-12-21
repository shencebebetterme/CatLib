/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:10:01 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Comparison
public import CatLib.FusionCategory.Pointed.Marked.Metric
public import CatLib.FusionCategory.Witt.LagrangianEmbedding
public import CatLib.GroupTheory.LagrangianExtension.FromMark

/-! # Marked pointed modular extensions of a symmetric category of characters -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]

/-- A realization of the symmetric base with all the one-dimensional characters labelled. -/
structure Base (k B : Type u) [Field k] [IsAlgClosed k] [CommGroup B] where
  P : PointedBraidedFusion k
  label : (B →* kˣ) ≃* P.U
  trivial (x : P.U) : scalar P x = 1

namespace Base
variable (S : Base k B)

omit [CharZero k] [Finite B] in
theorem central (X Y : S.P.carrier) : Centralizes X Y := by
  suffices h : ∀ Z : S.P.carrier, braidedCentralizer (⊤ : ObjectProperty S.P.carrier) Z by
    exact h X Y True.intro
  intro Z
  apply (transparent_iff_simple k Z).mpr
  intro j
  apply Centralizes.symm
  suffices h : braidedCentralizer (⊤ : ObjectProperty S.P.carrier) j.rep from h Z True.intro
  apply (transparent_iff_simple k j.rep).mpr
  intro i
  rw [centralizes_simples,polarization,S.trivial,S.trivial,S.trivial,one_mul,div_one]

theorem size : Nat.card S.P.U = Nat.card B := by
  rw [← Nat.card_congr S.label.toEquiv,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

theorem dimension_iff (i : Emb S.P C) (nd : IsMugerNondegenerate C.carrier) :
    i.F.essImage = braidedCentralizer i.F.essImage ↔ Nat.card C.U = Nat.card B ^ 2 := by
  let : SymmetricCategory S.P.carrier := { toBraidedCategory := S.P.braiding, symmetry := S.central }
  let := SimpleClass.fintype k S.P.carrier
  let := SimpleClass.fintype k C.carrier
  have a : (Nat.card S.P.U : ℝ) = fusionGlobalFPDim (C := S.P.carrier) k :=
    (pointed_iff_card_units k).mp (inferInstance : PointedTensorCategory k S.P.carrier).pointed
  have b : (Nat.card C.U : ℝ) = fusionGlobalFPDim (C := C.carrier) k :=
    (pointed_iff_card_units k).mp (inferInstance : PointedTensorCategory k C.carrier).pointed
  rw [S.size] at a
  constructor
  · intro h
    have d := FusionImage.globalFPDim_sq_of_selfCentralizing k i.F i.ff nd h
    rw [← a,← b] at d
    exact_mod_cast d.symm
  · intro h
    apply FusionImage.essImage_eq_centralizer_of_dim_sq k i.F i.ff nd
    rw [← a,← b,h,Nat.cast_pow]

/-- The marking is an actual fully faithful linear braided functor. -/
structure Extension where
  C : PointedBraidedFusion k
  i : Emb S.P C
  nd : IsMugerNondegenerate C.carrier
  centralizer : i.F.essImage = braidedCentralizer i.F.essImage

namespace Extension
variable {S} (X Y : Extension S)

def equivalent := LinearBraidedEmbedding.Over X.i Y.i

def chars : (B →* kˣ) →* X.C.U := (mark X.i).comp S.label.toMonoidHom

omit [CharZero k] [Finite B] in
theorem chars_injective : Function.Injective X.chars :=
  (mark_injective X.i).comp S.label.injective

omit [CharZero k] [Finite B] in
theorem chars_scalar (χ : B →* kˣ) : scalar X.C (X.chars χ) = 1 :=
  (mark_scalar X.i (S.label χ)).trans (S.trivial _)

omit [CharZero k] [Finite B] in
theorem equivalent_iff :
    X.equivalent Y ↔ ∃ e : X.C.U ≃* Y.C.U, (∀ x, scalar Y.C (e x) = scalar X.C x) ∧
      ∀ χ, e (X.chars χ) = Y.chars χ := by
  rw [equivalent,over_iff X.i Y.i]
  exact exists_congr fun e => and_congr_right fun _ =>
    ⟨fun h χ => h (S.label χ),fun h x => by obtain ⟨χ,rfl⟩ := S.label.surjective x; exact h χ⟩

end Extension
end Base
end CatLib.PointedBraidedFusion
