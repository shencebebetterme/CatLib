/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:47:47 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularTail
public import CatLib.CategoryTheory.Homological.CochainTransport

/-! # The complex of maps into iterated adjoint modules
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped ModuleCat
universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  {C D : Type*} [Category.{u} C] [Category.{u} D]
  {L : D ⥤ C} {U : C ⥤ D} {a : L ⊣ U} {V : D ⥤ ModuleCat.{u} k}
local notation "G" => Adjunction.toComonad a
local notation "P" => CatLib.Bar.power (Comonad.toFunctor (G))
local notation "T" => CatLib.Bar.term (Comonad.toFunctor (G))
local notation "M" => fun X => CategoryTheory.Functor.obj V (U.obj X)
namespace RegularTest
variable (r : RegularTest H a V)
local notation "A" => fun n X => RegularTest.iterate r n (U.obj X)
local notation "Z" => fun n W => tensorPower H n (CategoryTheory.Functor.obj V (U.obj W))
variable (n : ℕ) (X Y : C)
local notation "∂" => CatLib.Bar.d (Adjunction.counit a)
local notation "δ" => fun X => LeftCoaction.coact (RegularTest.coaction r X)
variable [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] [V.Faithful]
  [U.Additive] [U.Linear k] [V.Additive] [V.Linear k]

abbrev term (n : ℕ) := ModuleCat.of k (U.obj X ⟶ A n Y)
local notation "R₀" => CatLib.Bar.augmented (Adjunction.counit a) X
local notation "e" => fun n => LinearEquiv.toModuleIso (RegularTest.readLinear r n X Y)
local notation "d₀" => Augmented.differential (R₀) k Y

/-- The differential on morphisms into iterated adjoints. -/
abbrev d (n : ℕ) : r.term X Y n ⟶ r.term X Y (n+1) :=
  CochainTransport.differential (V := r.term X Y) (d₀) (e) n

abbrev complex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainTransport.complex (V := r.term X Y) (d₀) ((R₀).differential_sq k Y) (e)

/-- Equation (70), in the direction from bar cochains to tensors. -/
def iso : CatLib.Bar.complex a.counit X k Y ≅ r.complex X Y :=
  CochainTransport.iso (V := r.term X Y) (d₀) ((R₀).differential_sq k Y) (e)

theorem d_read (f : T (n+1) X ⟶ Y) :
    r.d X Y n (r.readLinear n X Y f) = r.readLinear (n+1) X Y ((∂) (n+1) X ≫ f) := by
  change r.readLinear (n+1) X Y ((∂) (n+1) X ≫
    (r.readLinear n X Y).symm (r.readLinear n X Y f)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- FGS Lemma 5.2. In particular the Cartier expression preserves
equivariance, including for arbitrary coefficients. -/
theorem realize_d (p : U.obj X ⟶ A n Y) :
    r.realize (n+1) X Y (r.d X Y n p) =
      cartier H (M Y) (M X) (δ X) (δ Y) n (r.realize n X Y p) := by
  obtain ⟨f, rfl⟩ := (r.readLinear n X Y).surjective p
  rw [d_read]
  exact r.value_d n X Y f

end RegularTest

end CatLib.DavydovYetter.Hopf
