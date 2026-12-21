/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:49:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Transport

/-! # The cotensor comparison theorem for comonadic pre-Hopf adjunctions -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a
open LaxCentralCoalgebra
variable [U.Monoidal] [a.IsMonoidal] [∀ X, IsIso (u a X)]
    [(Comonad.comparison a).IsEquivalence]
attribute [local instance] coalgebra
open Functor.LaxMonoidal
variable (p : MiddleLimit F)

omit [U.Monoidal] [a.IsMonoidal] in
theorem counit_nat {M N : Comodule H} (f : M ⟶ N) :
    F.map ((K a).inverse.map f) ≫ ((K a).counit.app N).f =
      ((K a).counit.app M).f ≫ f.f :=
  congrArg Comonad.Coalgebra.Hom.f ((K a).counit.naturality f)

theorem product_nat {M N P Q : Comodule H} (f : M ⟶ P) (g : N ⟶ Q) :
    letI := Monoidal.transport (K a)
    (Comonad.Coalgebra.Hom.f (f ⊗ₘ g)) ≫ (product a p P Q).incl =
      (product a p M N).incl ≫ (f.f ⊗ₘ g.f) := by
  let J := (K a).inverse
  change F.map (J.map f ⊗ₘ J.map g) ≫ δ F (J.obj P) (J.obj Q) ≫
      (((K a).counit.app P).f ⊗ₘ ((K a).counit.app Q).f) =
    (δ F (J.obj M) (J.obj N) ≫ (((K a).counit.app M).f ⊗ₘ ((K a).counit.app N).f)) ≫ _
  rw [← δ_natural_assoc,assoc,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  unfold J
  rw [counit_nat,counit_nat]

/-- The transported tensor is a cotensor on objects and arrows, with regular
unit. Its comparison constraints have the prescribed composites with the inclusions. -/
def IsCotensorComparison (p : MiddleLimit F) : Prop :=
  let E := K a
  letI := Monoidal.transport E
  (∀ M N, (product a p M N).obj = M ⊗ N) ∧
  (∀ {M N P Q : Comodule H} (f : M ⟶ P) (g : N ⟶ Q),
    (Comonad.Coalgebra.Hom.f (f ⊗ₘ g)) ≫ (product a p P Q).incl =
      (product a p M N).incl ≫ (f.f ⊗ₘ g.f)) ∧
  (Comonad.Coalgebra.a (𝟙_ (Comodule H)) = l F (𝟙_ C)) ∧
  ε (Monoidal.equivalenceTransported E).functor = 𝟙 _ ∧
  ∀ X Y, (Comonad.Coalgebra.Hom.f (μ (Monoidal.equivalenceTransported E).functor X Y)) ≫ δ F X Y =
    (product a p (E.functor.obj X) (E.functor.obj Y)).incl

theorem comparison_monoidal : IsCotensorComparison a p :=
  ⟨fun _ _ => rfl,fun f g => product_nat a p f g,K_co a (𝟙_ C),
    transport_epsilon (K a),product_map a p⟩

omit [∀ X, IsIso (u a X)] in
/-- Proposition 6.9. No tensor stability beyond preservation by F(1) on
the original pairs is imposed. -/
theorem preHopf_comparison (hl : ∀ X, IsIso (Adjunction.left a (𝟙_ C) X))
    (hr : ∀ X, IsIso (Adjunction.right a X (𝟙_ C))) (q : MiddleStable F) :
    letI := u_iso a hl
    (central a).Cotensorable ∧ IsCotensorComparison a p ∧
    (∀ X M, IsIso (Adjunction.left a X M)) ∧ (∀ M X, IsIso (Adjunction.right a M X)) := by
  have := u_iso a hl
  have := v_iso a hr
  exact ⟨cotensorable a p q,comparison_monoidal a p,
    fun X M => left_of_middle a p X M,fun M X => right_of_middle a p M X⟩

end CatLib.Bimonad.Induced
