/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalGenerators
public import CatLib.TensorCategory.Crossed.TwistedLocalCharges
public import CatLib.TensorCategory.Crossed.Gauging

/-! # Regauging the twisted-local crossing (EGNO 8.24.3)

The comparison functor with its usual tensor structure preserves the
braiding obtained by gauging. The calculation on homogeneous modules is
extended along simple decompositions in the category of modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory RightModules CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C) (et : IsConnectedEtaleAlgebraObject k A.X)
    (ρ : G →* End A)

local notation "D" => RightModules A.X
local notation "F" => Monad.free (rightModuleMonad A.X)

/-- For the descended crossing, the equivariant free-module comparison
is braided with respect to the gauged braiding. -/
theorem comparison_braided_of_quotient :
    letI := et.1.1
    letI := fusion k A.X et
    letI := SimpleClass.fintype k D
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := GaloisAlgebra.action A ρ
    letI : RigidCategory D := (fusion k A.X et).rigid
    letI : TensorGroupAction k G D := tensorAction k A ρ
    ∀ {γ : FusionGrading k D G} (b : CrossedBraiding γ),
      (∀ g M N (m : γ.component k D g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M) →
      letI := b.gauging
      letI := comparisonMonoidal A ρ
      ∀ X Y : C, μ (comparison A ρ) X Y ≫ (comparison A ρ).map (β_ X Y).hom =
        (β_ ((comparison A ρ).obj X) ((comparison A ρ).obj Y)).hom ≫ μ (comparison A ρ) Y X := by
  let := et.1.1
  let := fusion k A.X et
  let := SimpleClass.fintype k D
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := GaloisAlgebra.action A ρ
  let : RigidCategory D := (fusion k A.X et).rigid
  let : TensorGroupAction k G D := tensorAction k A ρ
  intro γ b hb
  let := b.gauging
  let := comparisonMonoidal A ρ
  intro X Y
  let Z := (comparison A ρ).obj Y
  let e := b.exchangeNat Z
  have hs (i : SimpleClass D) : OnFreeGenerator A Y i.rep (e.hom.app i.rep) := by
    change OnFreeGenerator A Y i.rep (b.exchange i.rep Z).hom
    rw [b.exchange_rep, b.withIso_hom]
    exact onFreeGenerator_homogeneous A ρ Y i.rep (γ.degree i) _
      (hb _ _ _ ((γ.component_simple_rep _ i).mpr rfl))
  have hex := onFreeGenerator_of_simple A Y e ((F).obj X)
    (IsMultifusionCategory.semisimple (k := k) _) hs
  apply EquivariantObject.Hom.ext
  change μ (F) X Y ≫ (F).map (β_ X Y).hom =
    e.hom.app ((F).obj X) ≫ μ (F) Y X
  apply (cancel_epi (δ (F) X Y)).mp
  rw [Functor.Monoidal.δ_μ_assoc, ← Category.assoc,
    freeCotensorator_exchange A Y e X hex, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id]

end CatLib.GaloisAlgebra
