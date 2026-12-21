/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:59:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Compatible

/-! # Representing an unaugmented Hopf monad in a braided category -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Functor.OplaxMonoidal BraidedCategory
variable {T : Monad C} [IsBimonad T]

/-- A monad isomorphism respecting both comonoidal structure maps. -/
structure Comparison (T U : Monad C) [IsBimonad T] [IsBimonad U] where
  i : T ≅ U
  tensor (X Y : C) : i.hom.app (X ⊗ Y) ≫ δ U.toFunctor X Y =
    δ T.toFunctor X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y)
  one : i.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η U.toFunctor = Functor.OplaxMonoidal.η T.toFunctor

namespace Comparison
variable {B : Augmented C} (f : Comparison T B.T)

def pull : Augmentation T where
  e := f.i.hom.toNatTrans ≫ B.a.e
  unit X := by
    change T.η.app X ≫ f.i.hom.app X ≫ B.a.e.app X = _
    erw [MonadHom.app_η_assoc,B.a.unit]
    rfl
  mul X := by
    change T.μ.app X ≫ f.i.hom.app X ≫ B.a.e.app X =
      T.map (f.i.hom.app X ≫ B.a.e.app X) ≫ f.i.hom.app X ≫ B.a.e.app X
    erw [MonadHom.app_μ_assoc,B.a.mul,← f.i.hom.toNatTrans.naturality_assoc,
      T.map_comp,assoc]
    rfl
  tensor X Y := by
    change δ T.toFunctor X Y ≫ ((f.i.hom.app X ≫ B.a.e.app X) ⊗ₘ
      (f.i.hom.app Y ≫ B.a.e.app Y)) = f.i.hom.app _ ≫ B.a.e.app _
    rw [← tensorHom_comp_tensorHom,← assoc,← f.tensor,assoc,B.a.tensor]
  one := by
    change f.i.hom.app _ ≫ B.a.e.app _ = _
    rw [B.a.one,f.one]

def lift : (⟨T,pull (B := B) f⟩ : Augmented C) ≅ B :=
  Augmented.isoMk f.i (fun _ => rfl) f.tensor

end Comparison

namespace CentralBialg
variable [BraidedCategory C]
open scoped HopfObj

def ofBraided (H : C) [BimonObj H] : CentralBialg C where
  X := H
  data := {
    s X := (β_ H X).hom
    natural f := braiding_naturality_right H f
    tensor X Y := braiding_tensor_right_hom H X Y
    unit := braiding_tensorUnit_right H
    comul X := by
      have h := braiding_naturality_left Δ[H] X
      rw [braiding_tensor_left_hom] at h
      exact h.symm
    counit X := by
      have h := braiding_naturality_left ε[H] X
      rw [braiding_tensorUnit_left] at h
      exact h.symm
    one X := by
      have h := braiding_naturality_left η[H] X
      rw [braiding_tensorUnit_left,assoc] at h
      exact h
    mul X := by
      have h := braiding_naturality_left μ[H] X
      rw [braiding_tensor_left_hom,assoc,assoc,assoc,assoc] at h
      exact h
    one_comul := Bimon.one_comul H
    mul_comul := BimonObj.mul_comul H
    one_counit := BimonObj.one_counit H
    mul_counit := Bimon.mul_counit H }

theorem ofBraided_hopf (H : C) [HopfObj H] [IsIso 𝒮[H]] : (ofBraided H).IsHopf :=
  ⟨fun X => inferInstanceAs (IsIso (β_ H X).hom),𝒮[H],
    ⟨fun X => braiding_naturality_left 𝒮[H] X,HopfObj.antipode_left H,
      HopfObj.antipode_right H⟩,inferInstanceAs (IsIso 𝒮[H])⟩

/-- Corollary 5.9. The comparison on the right has no augmentation condition. -/
theorem representable_iff (l : LeftFusionInvertible T) (q : RightFusionInvertible T) :
    (∃ a : Augmentation T, a.Compatible) ↔
      ∃ B : CentralBialg C, B.Standard ∧ B.IsHopf ∧ Nonempty (Comparison T B.realize.T) := by
  constructor
  · rintro ⟨a,t⟩
    let A : Augmented C := ⟨T,a⟩
    have p : Augmented.regular C A := a.regular (l _)
    let e := A.comparison p
    refine ⟨A.central p,(A.compatible_central p).mp t,?_,⟨⟨A.monadIso p,e.hom.tensor,
      e.hom.counit⟩⟩⟩
    exact ((A.central p).criterion.1.trans (A.central p).criterion.2).mp
      ⟨(Augmented.left_iff_iso e).mp l,(Augmented.right_iff_iso e).mp q⟩
  · rintro ⟨B,b,_,⟨f⟩⟩
    exact ⟨Comparison.pull (B := B.realize) f,
      Augmented.compatible_of_iso (Comparison.lift (B := B.realize) f) (B.compatible b)⟩

end CentralBialg
end CatLib.Bimonad
