/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:29:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Unit
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Associator

/-! # Naturality and the triangle for cotensor products -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable {A B M N P Q : Comodule H}

@[reassoc] theorem wl (X : Comodule H) (f : M ⟶ N) :
    (S.map (𝟙 X) f).f ≫ S.i X N = S.i X M ≫ X.A ◁ f.f := by
  rw [S.map_i]
  exact congrArg (S.i X M ≫ ·) (id_tensorHom X.A f.f)

@[reassoc] theorem wr (f : M ⟶ N) (X : Comodule H) :
    (S.map f (𝟙 X)).f ≫ S.i N X = S.i M X ≫ f.f ▷ X.A := by
  rw [S.map_i]
  exact congrArg (S.i M X ≫ ·) (tensorHom_id f.f X.A)

theorem ext {f g : M ⟶ S.obj N P} (h : f.f ≫ S.i N P = g.f ≫ S.i N P) :
    f = g := Comonad.Coalgebra.Hom.ext ((cancel_mono (S.i N P)).mp h)

theorem assoc_nat (f : A ⟶ B) (g : M ⟶ N) (k : P ⟶ Q) :
    S.map (S.map f g) k ≫ (S.assocIso B N Q).hom =
      (S.assocIso A M P).hom ≫ S.map f (S.map g k) := by
  apply S.ext
  rw [← cancel_mono (B.A ◁ S.i N Q)]
  simp only [Comonad.Coalgebra.comp_f,assoc]
  rw [S.assoc_i,S.map_i_assoc,S.map_i_assoc,tensorHom_comp_whiskerLeft,S.map_i,
    ← whiskerLeft_comp_tensorHom,← assoc ((S.map f g).f ⊗ₘ _),tensorHom_comp_whiskerRight,
    S.map_i,← whiskerRight_comp_tensorHom,assoc,associator_naturality,
    S.assoc_i_assoc]

theorem left_nat (f : M ⟶ N) :
    S.map (𝟙 (unit H)) f ≫ (S.leftUnitor N).hom = (S.leftUnitor M).hom ≫ f := by
  apply Comonad.Coalgebra.Hom.ext
  change (S.map (𝟙 (unit H)) f).f ≫ S.i (unit H) N ≫ eraseL N = (S.i (unit H) M ≫ eraseL M) ≫ f.f
  rw [S.wl_assoc,eraseL,eraseL,assoc,assoc]
  change _ ≫ H ◁ f.f ≫ _ = _
  rw [whisker_exchange_assoc,leftUnitor_naturality]

theorem right_nat_map (f : M ⟶ N) :
    S.map f (𝟙 (unit H)) ≫ (S.rightUnitor N).hom = (S.rightUnitor M).hom ≫ f := by
  apply Comonad.Coalgebra.Hom.ext
  change (S.map f (𝟙 (unit H))).f ≫ S.i N (unit H) ≫ eraseR N = (S.i M (unit H) ≫ eraseR M) ≫ f.f
  rw [S.wr_assoc,eraseR,eraseR,assoc,assoc]
  change _ ≫ f.f ▷ H ≫ _ = _
  rw [← whisker_exchange_assoc,rightUnitor_naturality]

theorem triangle (M N : Comodule H) :
    (S.assocIso M (unit H) N).hom ≫ S.map (𝟙 M) (S.leftUnitor N).hom =
      S.map (S.rightUnitor M).hom (𝟙 N) := by
  apply S.ext
  rw [Comonad.Coalgebra.comp_f,assoc,S.wl,S.wr]
  change _ ≫ _ ≫ M.A ◁ (S.i (unit H) N ≫ eraseL N) = _ ≫ (S.i M (unit H) ≫ eraseR M) ▷ N.A
  rw [whiskerLeft_comp,S.assoc_i_assoc,comp_whiskerRight,eraseL,eraseR]
  change _ ≫ _ ≫ (α_ M.A H N.A).hom ≫ _ = _
  rw [whiskerLeft_comp,comp_whiskerRight,← associator_naturality_middle_assoc,
    MonoidalCategory.triangle]

end Cotensor
end CatLib.Bimonad
