/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:21:06 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalGrading
public import CatLib.TensorCategory.Crossed.TwistedLocalIso
public import CatLib.TensorCategory.Crossed.TwistedLocalUnits
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal

/-! # Crossed braiding from the charges of simple modules

The grading is reconstructed from the twisted-locality equation for a
connected étale algebra. The crossed braiding descends the ambient braiding
through the relative tensor products, and twisting scalars gives the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory BraidedCategory RightModules CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C) (et : IsConnectedEtaleAlgebraObject k A.X)
    (ρ : G →* End A)

local notation "D" => RightModules A.X

/-- If each simple module has a unique twisted-local degree, the modules form
a crossed braided fusion category. The theorem specifies both the components
and the value of each crossing after the tensor quotient. -/
theorem exists_crossedBraiding_of_simple_charges :
    letI := et.1.1
    letI := fusion k A.X et
    letI := SimpleClass.fintype k D
    letI : CentralMonObj A.X := braidedCentralMonObj A
    letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
    letI := GaloisAlgebra.action A ρ
    letI : RigidCategory D := (fusion k A.X et).rigid
    letI : TensorGroupAction k G D := tensorAction k A ρ
    (∀ i : SimpleClass D, ∃! g : G, IsTwistedLocal A ρ g i.rep) →
      ∃ (γ : FusionGrading k D G) (b : CrossedBraiding γ),
        (∀ g M, γ.component k D g M ↔ IsTwistedLocal A ρ g M) ∧
        ∀ g M N (m : γ.component k D g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
          (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M := by
  let := et.1.1
  let := fusion k A.X et
  let := SimpleClass.fintype k D
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := GaloisAlgebra.action A ρ
  let : RigidCategory D := (fusion k A.X et).rigid
  let : TensorGroupAction k G D := tensorAction k A ρ
  intro charge
  obtain ⟨γ, component⟩ := exists_twistedLocalGrading k A et ρ charge
  have delta (g : G) (M N : D) : δ (act D g) M N = (twistTensorIso A ρ g M N).inv := by
    apply (cancel_epi (μ (act D g) M N)).mp
    exact (Functor.Monoidal.μ_δ (act D g) M N).trans (twistTensorIso A ρ g M N).hom_inv_id.symm
  let b : CrossedBraiding γ := {
    translate := fun h {g M} m => (component _ _).mpr (isTwistedLocal_twist A ρ ((component g M).mp m) h)
    cross := fun {g M} m N => twistedCrossingIso k A et ρ g M N ((component g M).mp m)
    naturality_left := fun {g M M'} m m' f N => by
      have eq := twistedCrossing_natural A ρ g M N ((component g M).mp m) ((component g M').mp m') f (𝟙 N)
      erw [tensorHom_id, (twist A ρ g).map_id N, id_tensorHom] at eq
      exact eq
    naturality_right := fun {g M N N'} m f => by
      have eq := twistedCrossing_natural A ρ g M N ((component g M).mp m) ((component g M).mp m) (𝟙 M) f
      erw [id_tensorHom, tensorHom_id] at eq
      exact eq
    equivariance := fun h {g M} m N => twistedCrossing_equivariance A ρ h g M N ((component g M).mp m)
    hexagon_forward := fun {g M} m N P => by
      erw [delta]
      exact twistedCrossing_forward A ρ g M N P ((component g M).mp m)
    hexagon_reverse := fun {g h M N} m n P =>
      twistedCrossing_reverse A ρ g M N P ((component g M).mp m) ((component h N).mp n)
    unit_right := fun {g M} m => twistedCrossing_unit_right A ρ g M ((component g M).mp m)
    unit_left := fun N => twistedCrossing_unit_left A ρ N ((component _ _).mp (γ.component k D 1).prop_unit) }
  exact ⟨γ, b, component, fun g M N m => quotient_twistedCrossingIso k A et ρ g M N ((component g M).mp m)⟩

end CatLib.GaloisAlgebra
