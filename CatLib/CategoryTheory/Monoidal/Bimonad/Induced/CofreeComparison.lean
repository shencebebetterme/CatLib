/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:58:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.CanonicalMonoidal

/-! # Identification of the right adjoint with the cofree comodule functor -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}
variable (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] (p : B a)
local notation "H" => F.obj (𝟙_ C)
attribute [local instance] coalgebra
open LaxCentralCoalgebra
local notation "J" => Equivalence.functor (K a)
variable [∀ X, IsIso (u a X)] [(Comonad.comparison a).IsEquivalence]

local notation "S" => chosen a p
open Functor.LaxMonoidal Functor.Monoidal
local notation "T" => tensorComonad H

def cofreeIso : U ⋙ (J) ≅ (T).cofree :=
  NatIso.ofComponents (fun X => Comonad.Coalgebra.isoMk
    (A := (J).obj (U.obj X)) (B := (T).cofree.obj X) (asIso (u a X)) (by
      change ((J).obj (U.obj X)).a ≫ H ◁ u a X = u a X ≫ l F (𝟙_ C) ▷ X ≫ (α_ _ _ _).hom
      rw [K_co]
      exact lu a X)) (by
    intro X Y f
    exact Comonad.Coalgebra.Hom.ext (u_nat a f))

omit [U.Monoidal] [a.IsMonoidal] in
@[reassoc] theorem compare_counit (X : D) :
    ((cofreeIso a).hom.app X).f ≫ (T).adj.counit.app X = a.counit.app X := by
  rw [Cotensor.adj_e]
  change u a X ≫ η F ▷ X ≫ (λ_ X).hom = _
  rw [u_counit_assoc,Iso.inv_hom_id,comp_id]
  rfl

omit [U.Monoidal] [a.IsMonoidal] in
theorem compare_unit (X : C) :
    (J).map (a.unit.app X) ≫ (cofreeIso a).hom.app (F.obj X) =
      (T).adj.unit.app ((J).obj X) := by
  apply Comonad.Coalgebra.Hom.ext
  rw [Cotensor.adj_u]
  exact (u_free a X).trans (K_co a X).symm

theorem undo (X Y : C) :
    letI := (S).monoidal
    letI := monoidal a p
    (μ (J) X Y).f ≫ δ F X Y = (S).i ((J).obj X) ((J).obj Y) := by
  let := (S).monoidal
  let := monoidal a p
  have t : μ (J) X Y ≫ split a p X Y = 𝟙 _ := μ_δ (J) X Y
  rw [← split_i a p X Y,← assoc,← Comonad.Coalgebra.comp_f,t,Comonad.Coalgebra.id_f,id_comp]

theorem undo_unit :
    letI := (S).monoidal
    letI := monoidal a p
    (ε (J)).f = 𝟙 H := by
  let := (S).monoidal
  let := monoidal a p
  have t : ε (J) ≫ unitMap a = 𝟙 _ := ε_η (J)
  have u := congrArg Comonad.Coalgebra.Hom.f t
  change (ε (J)).f ≫ 𝟙 H = 𝟙 H at u
  exact (comp_id _).symm.trans u

end CatLib.Bimonad.Exactness
