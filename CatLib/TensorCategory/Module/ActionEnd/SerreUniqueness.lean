/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:02:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RelativeSerre

/-! # Uniqueness of the relative Serre functor with its pairings -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
attribute [local instance] additiveRight

variable {S T : M ⥤ M} (s : ∀ m n, (H m n)ᘁ ≅ H n (S.obj m))
    (t : ∀ m n, (H m n)ᘁ ≅ H n (T.obj m))

def compareHom (m n : M) : (n ⟶ S.obj m) ≃ (n ⟶ T.obj m) :=
  (serreDuality h s m n).toEquiv.trans (serreDuality h t m n).symm.toEquiv

theorem compare_pair {m n : M} (u : n ⟶ S.obj m) (X : C) (g : X ⊙ₗ m ⟶ n) :
    pair h t (compareHom h s t m n u) X g = pair h s u X g := by
  change _ ≫ serreDuality h t m n ((serreDuality h t m n).symm (serreDuality h s m n u)) =
    _ ≫ serreDuality h s m n u
  rw [LinearEquiv.apply_symm_apply]

variable (hs : SerreNaturality h s) (ht : SerreNaturality h t)
include hs ht

theorem compare_post {m n l : M} (u : l ⟶ S.obj m) (f : n ⟶ l) :
    compareHom h s t m n (f ≫ u) = f ≫ compareHom h s t m l u := by
  apply (serreDuality h t m n).injective
  rw [← pair_eval,← pair_eval,← ht.post,compare_pair,compare_pair,hs.post]

theorem compare_pre {m n l : M} (u : l ⟶ S.obj m) (f : m ⟶ n) :
    compareHom h s t n l (u ≫ S.map f) = compareHom h s t m l u ≫ T.map f := by
  apply (serreDuality h t n l).injective
  rw [← pair_eval,← pair_eval,ht.pre,compare_pair,compare_pair,hs.pre]

def compareAt (m : M) : S.obj m ≅ T.obj m :=
  Yoneda.ext _ _ (fun {_} => compareHom h s t m _) (fun {_} => (compareHom h s t m _).symm)
    (fun _ => Equiv.symm_apply_apply _ _) (fun _ => Equiv.apply_symm_apply _ _)
    (fun f g => compare_post h s t hs ht g f)

/-- The representing objects agree naturally in the source. -/
def comparison : S ≅ T :=
  NatIso.ofComponents (compareAt h s t hs ht) fun {m n} f => by
    change S.map f ≫ compareHom h s t n _ (𝟙 _) = compareHom h s t m _ (𝟙 _) ≫ T.map f
    rw [← compare_post h s t hs ht,← compare_pre h s t hs ht,comp_id,id_comp]

theorem comparison_pair {m n : M} (u : n ⟶ S.obj m) (X : C) (g : X ⊙ₗ m ⟶ n) :
    pair h t (u ≫ (comparison h s t hs ht).hom.app m) X g = pair h s u X g := by
  change pair h t (u ≫ compareHom h s t m _ (𝟙 _)) X g = _
  rw [← compare_post h s t hs ht,comp_id,compare_pair]

theorem comparison_unique (e : S ⟶ T)
    (he : ∀ m n (u : n ⟶ S.obj m) X (g : X ⊙ₗ m ⟶ n),
      pair h t (u ≫ e.app m) X g = pair h s u X g) :
    e = (comparison h s t hs ht).hom := by
  ext m
  apply (serreDuality h t m (S.obj m)).injective
  rw [← pair_eval,← pair_eval]
  simpa using (he m _ (𝟙 _) _ (h m _).eval).trans
    (comparison_pair h s t hs ht (𝟙 (S.obj m)) _ (h m _).eval).symm

end CatLib.ActionEnd.Serre
