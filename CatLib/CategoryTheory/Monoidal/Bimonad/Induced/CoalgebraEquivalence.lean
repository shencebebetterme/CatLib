/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:45:33 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # Equivalence on coalgebras induced by an isomorphism of comonads -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {D : Type*} [Category* D] {S T : Comonad D}

def push (i : S ⟶ T) : S.Coalgebra ⥤ T.Coalgebra where
  obj M := {
    A := M.A
    a := M.a ≫ i.app M.A
    counit := by rw [assoc,i.app_ε,M.counit]
    coassoc := by
      rw [assoc,i.app_δ,M.coassoc_assoc,assoc,i.naturality_assoc,T.map_comp] }
  map {M N} f := {
    f := f.f
    h := by
      change (M.a ≫ i.app M.A) ≫ T.map f.f = f.f ≫ N.a ≫ i.app N.A
      rw [assoc,← i.naturality,f.h_assoc] }

def pushUnit (i : S ≅ T) : 𝟭 S.Coalgebra ≅ push i.hom ⋙ push i.inv :=
  NatIso.ofComponents (fun M => Comonad.Coalgebra.isoMk
    (A := M) (B := (push i.inv).obj ((push i.hom).obj M)) (Iso.refl M.A) (by
    change M.a ≫ S.map (𝟙 M.A) = 𝟙 _ ≫ (M.a ≫ i.hom.app M.A) ≫ i.inv.app M.A
    rw [S.map_id,comp_id,id_comp,assoc,
      show i.hom.app M.A ≫ i.inv.app M.A = 𝟙 _ from (ComonadIso.toNatIso i).hom_inv_id_app _,
      comp_id])) (by
        intro X Y f
        ext
        exact (comp_id f.f).trans (id_comp f.f).symm)

def pushEquivalence (i : S ≅ T) : S.Coalgebra ≌ T.Coalgebra where
  functor := push i.hom
  inverse := push i.inv
  unitIso := pushUnit i
  counitIso := (pushUnit i.symm).symm
  functor_unitIso_comp M := by
    ext
    exact comp_id (𝟙 M.A)

end CatLib.Bimonad.Induced
