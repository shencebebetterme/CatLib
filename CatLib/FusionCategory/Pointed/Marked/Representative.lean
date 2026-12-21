/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:29:12 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Induction

/-! # Recognizing a marked extension from a braided functor to a modular category -/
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
open Witt
namespace Base
variable {S : Base k B} {X Y : S.Extension} {Z : Witt.Model k}
  (p : Witt.Product X.model Y.model Z)
  {T W : LagrangianExtension k B}

/-- The given target is pointed and the given functor is a Lagrangian embedding
representing the prescribed class. -/
def Represents (a : S.Components) (M : Witt.Model k) (F : S.P.carrier ⥤ M.C)
    [F.Additive] [F.Linear k] [F.Braided] : Prop :=
  ∃ (pt : IsPointedTensorCategory (C := M.C)) (ff : F.FullyFaithful),
    let i : Emb S.P (pointed M pt) := { F := F, ff := ff }
    ∃ h : i.F.essImage = braidedCentralizer i.F.essImage,
      component (S := S) ⟨pointed M pt,i,M.nd,h⟩ = a

theorem represents_of_labels (a : Presents X T) (b : Presents Y W)
    (M : Witt.Model k) (F : S.P.carrier ⥤ M.C) [F.Additive] [F.Linear k] [F.Braided]
    (R : LagrangianExtension k B) (mul : R.classOf = T.classOf * W.classOf)
    (pt : IsPointedTensorCategory (C := M.C))
    (e : R.E ≃* (Skeleton M.C)ˣ)
    (q : ∀ x, raw k M.C (e x) = R.form.q x)
    (r : ∀ χ, e (R.mark χ) = Units.map (Skeleton.monoidHom F) (S.label χ)) :
    Represents (component X * component Y) M F := by
  let P := pointed M pt
  let f : Arrow S.P P := ⟨F⟩
  have inj : Function.Injective (units (arr f)) := by
    intro x y h
    obtain ⟨χ,rfl⟩ := S.label.surjective x
    obtain ⟨ψ,rfl⟩ := S.label.surjective y
    exact congrArg S.label (R.mark_injective (e.injective ((r χ).trans (h.trans (r ψ).symm))))
  let := full_of_injective f inj
  let := f.isTensorFunctor
  let i : Emb S.P P := { F := f.F, ff := .ofFullyFaithful _ }
  have h := (S.dimension_iff i M.nd).mpr ((Nat.card_congr e.toEquiv).symm.trans R.size)
  let V : S.Extension := ⟨P,i,M.nd,h⟩
  have t : Presents V R := ⟨e,q,r⟩
  refine ⟨pt,i.ff,h,?_⟩
  change component V = _
  apply S.metricIso.injective
  rw [map_mul]
  exact t.read_component.trans (mul.trans
    (congrArg₂ (· * ·) a.read_component.symm b.read_component.symm))

end Base
end CatLib.PointedBraidedFusion