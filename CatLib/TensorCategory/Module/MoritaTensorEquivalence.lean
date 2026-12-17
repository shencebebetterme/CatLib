/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:47:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.FusionCategory.Center.Linear
public import CatLib.TensorCategory.Module.RegularDual
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Classification

/-! # Linear tensor equivalences and categorical Morita theory

A tensor equivalence changes the right-hand category of a Morita witness
by precomposition. Its functor on Drinfeld centers carries the original
underlying maps and preserves braidings and scalars. See EGNO, §7.16.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  {D B : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [Category* B] [Abelian B] [Linear k B] [MonoidalCategory B]

/-- Precomposing a Morita comparison by a tensor equivalence `B ≃ D`
gives a comparison `B^rev ≃ Fun_C(M,M)` on the same module category. -/
def MoritaDualEquivalence.ofTensorEquivalence {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] (t : MoritaDualEquivalence (C := C) (D := D) k M)
    (e : B ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    MoritaDualEquivalence (C := C) (D := B) k M where
  equiv := (reversedEquivalence e).trans t.equiv
  monoidal := inferInstanceAs ((reversedEquivalence e).functor ⋙ t.equiv.functor).Monoidal
  linear r f g m := by
    let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    change (t.equiv.functor.map (e.functor.map (r • f + g)).mop).unmop.hom.hom.app m = _
    rw [e.functor.map_add, e.functor.map_smul]
    exact t.linear r _ _ m

/-- A linear tensor equivalence `C ≃ D` gives `C ∼ D` using the regular
module category of `C`. -/
theorem areCategoricallyMoritaEquivalent_of_tensorEquivalence [LocallyFinite k C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    AreCategoricallyMoritaEquivalent.{u,v} k C D := by
  obtain ⟨M,cat,ab,lin,act,h,ex,⟨t⟩⟩ := areCategoricallyMoritaEquivalent_refl k C
  let := e.inverseMonoidal
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  let : e.symm.functor.Monoidal := inferInstanceAs e.inverse.Monoidal
  exact ⟨M,cat,ab,lin,act,h,ex,⟨t.ofTensorEquivalence e.symm⟩⟩

/-- A linear tensor equivalence induces a braided equivalence of Drinfeld
centers, with `f ↦ F(f)` on underlying morphisms. -/
theorem HaveEquivalentCenters.ofTensorEquivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    HaveEquivalentCenters k C D := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let E := FusionCenter.mapEquivalence e.functor
  refine ⟨E.asEquivalence, ⟨inferInstanceAs E.Braided⟩, ?_⟩
  intro X Y r f g h w
  change e.functor.map h.f = r • e.functor.map f.f + e.functor.map g.f
  rw [w, e.functor.map_add, e.functor.map_smul]

namespace FusionCenter
section Additive
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
  [MonoidalPreadditive A] [MonoidalPreadditive B] [MonoidalLinear k A] [MonoidalLinear k B]

/-- An additive linear tensor functor which is an equivalence induces
`Z(A) ≃ᵇʳ Z(B)` also for preadditive base categories. -/
def linearMapEquivalence (F : A ⥤ B) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear k] :
    LinearBraidedEquivalence k (Center A) (Center B) where
  equiv := (mapEquivalence F).asEquivalence
  braided := inferInstanceAs (mapEquivalence F).Braided
  additive := ⟨fun {_ _ f g} => Center.ext _ _ (F.map_add (f := f.f) (g := g.f))⟩
  linear := ⟨fun f r => Center.ext _ _ (F.map_smul r f.f)⟩
end Additive

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D]
  (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k]

/-- The bundled linear braided equivalence `Z(C) ≃ Z(D)` induced by `e`. -/
def braidedEquivalence : LinearBraidedEquivalence k (Center C) (Center D) := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact linearMapEquivalence e.functor

end FusionCenter
end CatLib
