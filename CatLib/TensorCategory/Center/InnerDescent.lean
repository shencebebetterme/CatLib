/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:07:29 +08:00
-/
module

public import CatLib.TensorCategory.Center.InnerCrossing
public import CatLib.CategoryTheory.Monoidal.IntertwiningSquare
public import CatLib.CategoryTheory.Abelian.EpiDescent
public import CatLib.TensorCategory.Center.Dominance
public import CatLib.TensorCategory.Distinguished.RadfordUnitStructure
public import CatLib.TensorCategory.Distinguished.RadfordConjugation

/-! # Innerness of a tensor equivalence with trivial central lift -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Inner
open CategoryTheory MonoidalCategory Limits Category
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {K : C ⥤ C} {m : C} (e : K ⋙ tensorRight m ≅ tensorLeft m)

def pair (X Y : C) : (K.obj X ⊗ K.obj Y) ⊗ m ⟶ m ⊗ X ⊗ Y :=
  (α_ _ _ _).hom ≫ K.obj X ◁ e.hom.app Y ≫ (α_ _ _ _).inv ≫
    e.hom.app X ▷ Y ≫ (α_ _ _ _).hom

theorem pair_natural {X Y Z W : C} (f : X ⟶ Z) (g : Y ⟶ W) :
    (K.map f ⊗ₘ K.map g) ▷ m ≫ pair e Z W = pair e X Y ≫ m ◁ (f ⊗ₘ g) := by
  have n {A B : C} (v : A ⟶ B) :
      FactorTransport.Intertwines (e.app A) (e.app B) (K.map v) v :=
    e.hom.naturality v
  simpa only [FactorTransport.Intertwines,FactorTrees.stack,FactorTrees.insert,pair,
    Iso.trans_hom,Iso.refl_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    whiskerLeft_id,comp_id,Iso.app_hom] using (n f).tensor (n g)
end

open FiniteTensorCategory
attribute [local instance] FusionCenter.centerRigid

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] (K : C ⥤ C) [K.Monoidal] [K.IsEquivalence]
    (w : Center.forget C ≅ Center.forget C ⋙ K) [w.hom.IsMonoidal]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
include w a in
theorem exists_crossing :
    ∃ m : C, IsTensorInvertible m ∧
      Nonempty (Radford.Crossing (F := K) (G := 𝟭 C) (Functor.Monoidal.μIso K)
        (Functor.Monoidal.μIso (𝟭 C)) m) := by
  obtain ⟨m,hm,h⟩ := scalar_of_trivial_lift (k := k) a K w
  let ep (X : C) : Epi (a.counit.app X) := epi_counit k (split_of_isAlgClosed C k) a X
  let := (tensorRightAdjunction (ᘁm) m).isRightAdjoint
  let := (tensorLeftAdjunction m (mᘁ)).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁm) m).isLeftAdjoint
  obtain ⟨e,r⟩ := EpiDescent.extendIso (F := K ⋙ tensorRight m) (G := tensorLeft m)
    a.counit (cross K w m) (all_maps K w m a h)
  refine ⟨m,hm,⟨fun X => e.app X,fun f => e.hom.naturality f,fun X Y => ?_⟩⟩
  change μ K X Y ▷ m ≫ e.hom.app (X ⊗ Y) =
    (α_ _ _ _).hom ≫ K.obj X ◁ e.hom.app Y ≫ (α_ _ _ _).inv ≫
      e.hom.app X ▷ Y ≫ (α_ _ _ _).hom ≫ m ◁ 𝟙 (X ⊗ Y)
  rw [whiskerLeft_id,comp_id]
  change _ = pair e X Y
  let f := a.counit.app X
  let g := a.counit.app Y
  let := MultiringCategory.epi_tensorHom k f g
  let := MultiringCategory.epi_tensorHom k (K.map f) (K.map g)
  let : Epi ((K.map f ⊗ₘ K.map g) ▷ m) :=
    inferInstanceAs (Epi ((tensorRight m).map (K.map f ⊗ₘ K.map g)))
  apply (cancel_epi ((K.map f ⊗ₘ K.map g) ▷ m)).mp
  have n : K.map (f ⊗ₘ g) ▷ m ≫ e.hom.app (X ⊗ Y) =
      e.hom.app _ ≫ m ◁ (f ⊗ₘ g) := e.hom.naturality (f ⊗ₘ g)
  erw [pair_natural,← comp_whiskerRight_assoc,μ_natural,comp_whiskerRight,assoc,n,← assoc]
  apply congrArg (· ≫ m ◁ (f ⊗ₘ g))
  unfold pair
  erw [r (I.obj X ⊗ I.obj Y),r (I.obj X),r (I.obj Y)]
  exact cross_tensor K w m _ _

include w in
/-- The canonical right adjoint supplies the required epimorphic covers. -/
theorem crossing_of_trivial_lift :
    ∃ m : C, IsTensorInvertible m ∧
      Nonempty (Radford.Crossing (F := K) (G := 𝟭 C) (Functor.Monoidal.μIso K)
        (Functor.Monoidal.μIso (𝟭 C)) m) := by
  choose E ev bij using fun V : C => exists_end k V
  exact exists_crossing (k := k) K w (adjunction E ev bij).2

include w in
/-- A tensor equivalence with a trivial lift through the center is inner.
Conjugating its values by an invertible object gives the identity with the
usual contraction tensorator. -/
theorem inner_of_trivial_lift :
    ∃ (m : C) (hm : IsTensorInvertible m)
      (i : (𝟭 C) ≅ K ⋙ tensorLeft (mᘁ : C) ⋙ tensorRight m),
      Nonempty (Radford.MonoidalComparison (Functor.Monoidal.μIso (𝟭 C))
        (Radford.conjugationTensor (Functor.Monoidal.μIso K) hm) i) := by
  obtain ⟨m,hm,⟨s⟩⟩ := crossing_of_trivial_lift (k := k) K w
  exact ⟨m,hm,s.conjugationIso hm,
    ⟨.ofSource _ (s.conjugationIso_tensor hm) inferInstance (fun _ _ => rfl)⟩⟩

end CatLib.CentralEnd.Inner
