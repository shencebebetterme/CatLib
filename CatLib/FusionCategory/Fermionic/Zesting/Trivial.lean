/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:09:56 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Shift

/-! # When the scalar factors cancel the markings are equivalent -/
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

abbrev inclusion := Plain.forget (isFermion M.i)

def includeBase : M.base ⋙ M.inclusion ≅ M.i.F := Iso.refl _

instance : M.includeBase.hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ ε M.i.F) ≫ 𝟙 _ = _
    simp
  tensor X Y := by
    change (𝟙 _ ≫ μ M.i.F X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ M.i.F X Y
    simp

def family : TensorGenerators ℂ M.P M.X.C where
  functor := M.inclusion
  ff := Plain.ff _
  generate W := by
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ W
    exact ⟨n,fun r => Plain.tag _ (v r),⟨e.symm⟩⟩

variable {M N} (s : Shift M N 1 1)

def Shift.image (s : Shift M N 1 1) : TensorGenerators ℂ M.P N.X.C := by
  let := s.data.toBraided
  refine {
    functor := s.F ⋙ N.inclusion
    ff := s.ff.comp (Plain.ff _)
    generate := ?_ }
  intro W
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ W
  choose A _ w using s.hits
  exact ⟨n,A ∘ v,⟨biproduct.mapIso (fun r => (w (v r)).some) ≪≫ e.symm⟩⟩

include s in
theorem Shift.trivial : M.cls = N.cls := by
  let := s.data.toBraided
  let : s.iso.hom.IsMonoidal := ⟨s.unit,s.tensor⟩
  let w := (Functor.associator M.base s.F N.inclusion).symm ≪≫
    Functor.isoWhiskerRight s.iso N.inclusion ≪≫ N.includeBase
  let : w.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator M.base s.F N.inclusion).inv ≫
      Functor.whiskerRight s.iso.hom N.inclusion ≫ N.includeBase.hom))
  apply Quotient.sound
  exact LinearBraidedEmbedding.Over.generators (i := M.i) (j := N.i) M.family s.image
    (fun X Y => Functor.LaxBraided.braided (F := M.inclusion) X Y)
    (fun X Y => Functor.LaxBraided.braided (F := s.F ⋙ N.inclusion) X Y)
    M.base M.includeBase w

end Marked
end CatLib.Fermionic.Zest