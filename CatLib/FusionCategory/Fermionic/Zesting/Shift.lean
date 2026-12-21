/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:09:01 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Scalar
public import CatLib.FusionCategory.Fermionic.Zesting.Marked

/-! # Composing scalar changes of marked closures -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ}
namespace Marked
open Functor.LaxMonoidal
variable (M N Q : Marked B) {a b v w : ℂ}

abbrev P := Plain (isFermion M.i)

def base : B.C ⥤ M.P where
  obj V := ⟨false,M.i.F.obj V,ScalarMonodromy.one_iff.mpr (neutral M.i V)⟩
  map l := Plain.lift (M.i.F.map l)
  map_id V := Plain.ext (M.i.F.map_id V)
  map_comp l k := Plain.ext (M.i.F.map_comp l k)

instance baseMonoidal : M.base.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Plain.iso (Functor.Monoidal.εIso M.i.F)
  μIso := fun X Y => Plain.iso (Functor.Monoidal.μIso M.i.F X Y)
  μIso_hom_natural_left := fun l Y => Plain.ext (μ_natural_left M.i.F l Y)
  μIso_hom_natural_right := fun X l => Plain.ext (μ_natural_right M.i.F X l)
  associativity := fun X Y Z => Plain.ext (Functor.LaxMonoidal.associativity M.i.F X Y Z)
  left_unitality := fun X => Plain.ext (Functor.LaxMonoidal.left_unitality M.i.F X)
  right_unitality := fun X => Plain.ext (Functor.LaxMonoidal.right_unitality M.i.F X) }

/-- A comparison on homogeneous objects, keeping track of the factors in
the associativity and braiding squares, with its restriction to the base. -/
structure Shift (M N : Marked B) (a v : ℂ) where
  F : M.P ⥤ N.P
  [additive : F.Additive]
  [linear : F.Linear ℂ]
  ff : F.FullyFaithful
  hits (j : SimpleClass N.X.C) : ∃ Y : M.P, Simple Y.obj ∧ Nonempty ((F.obj Y).obj ≅ j.rep)
  parity (Y : M.P) : (F.obj Y).odd = Y.odd
  data : Scalar F Plain.odd a v
  iso : M.base ⋙ F ≅ N.base
  unit : (data.ε.hom ≫ F.map (ε M.base)) ≫ iso.hom.app _ = ε N.base
  tensor (Y Z : B.C) :
    ((data.μ (M.base.obj Y) (M.base.obj Z)).hom ≫ F.map (μ M.base Y Z)) ≫
      iso.hom.app (Y ⊗ Z) = (iso.hom.app Y ⊗ₘ iso.hom.app Z) ≫ μ N.base Y Z

attribute [instance] Shift.additive Shift.linear
variable {M N Q}

def Shift.comp (s : Shift M N a v) (t : Shift N Q b w) : Shift M Q (a*b) (v*w) where
  F := s.F ⋙ t.F
  ff := s.ff.comp t.ff
  hits j := by
    obtain ⟨Y,h,⟨u⟩⟩ := t.hits j
    obtain ⟨Z,k,⟨l⟩⟩ := s.hits (SimpleClass.of Y.obj)
    exact ⟨Z,k,⟨(Plain.forget (isFermion Q.i)).mapIso
      (t.F.mapIso (Plain.iso (X := s.F.obj Z) (Y := Y) (l ≪≫ SimpleClass.repOfIso _))) ≪≫ u⟩⟩
  parity Y := (t.parity _).trans (s.parity Y)
  data := s.data.comp t.data s.parity
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s.iso t.F ≪≫ t.iso
  unit := by
    simp only [Scalar.comp,Iso.trans_hom,Functor.mapIso_hom,Functor.comp_map,NatTrans.comp_app,
      Iso.symm_hom,Functor.isoWhiskerRight_hom,Functor.associator_inv_app,Functor.whiskerRight_app,Category.id_comp,Category.assoc,
      ← t.F.map_comp]
    rw [← Category.assoc (t.F.map _),← t.F.map_comp,s.unit]
    exact (Category.assoc _ _ _).symm.trans t.unit
  tensor Y Z := by
    simp only [Scalar.comp,Iso.trans_hom,Functor.mapIso_hom,Functor.comp_map,NatTrans.comp_app,
      Iso.symm_hom,Functor.isoWhiskerRight_hom,Functor.associator_inv_app,Functor.whiskerRight_app,Category.id_comp,Category.assoc,
      ← t.F.map_comp]
    rw [← Category.assoc (t.F.map _),← t.F.map_comp,s.tensor,t.F.map_comp,Category.assoc,← t.data.nat_assoc,
      ← Category.assoc (t.data.μ _ _).hom,t.tensor,
      ← Category.assoc,tensorHom_comp_tensorHom]

end Marked
end CatLib.Fermionic.Zest