/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:37:17 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.RestrictedInduction

/-! # Uniqueness of the parameters in Galindo–Jones, Theorem 4.8 -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)
variable [Fintype G]
local notation "Ind" => induction G C
local notation "I" => 𝟙_ (EquivariantObject G C)

/-- Every object of E occurs as a summand of a compatible carrier. -/
theorem carrierImage_objects : carrierImage T.objects = T.E := by
  ext A
  constructor
  · rintro ⟨X,⟨x,_⟩,⟨r⟩⟩
    exact T.closed.of_retract r x
  intro a
  obtain ⟨Y,y,p,i,e⟩ := T.traceMap_factors k (X := (Ind).obj A) (T.induced_mem k a)
  refine ⟨Y,y,⟨⟨inductionι G A ≫ p.hom, i.hom ≫ inductionπ G A,?_⟩⟩⟩
  rw [Category.assoc,← Category.assoc p.hom,← comp_hom,e,T.traceMap_identity k a]

omit [Fintype G] in
theorem le_carrierKernel : T.H ≤ carrierKernel T.objects := by
  intro h a
  apply (mem_carrierKernel_iff _ _).mpr
  rintro X Y ⟨x,hx⟩ ⟨y,hy⟩ f
  rw [hx h a,hy h a,T.natural a x y]

/-- An element outside H moves the vector supplied by the identity
summand of the induced unit, even after projection to the compatible part. -/
theorem carrierKernel_objects : carrierKernel T.objects = T.H := by
  refine le_antisymm ?_ (T.le_carrierKernel k)
  intro g hg
  by_contra ng
  let A := 𝟙_ C
  let X := (Ind).obj A
  let a : T.E A := T.closed.unit
  let t := T.traceMap (X := X) (T.induced_mem k a)
  obtain ⟨Y,y,p,i,e⟩ := T.traceMap_factors k (X := X) (T.induced_mem k a)
  have fac : p.hom ≫ i.hom = t.hom := congrArg Hom.hom e
  have eq := (mem_carrierKernel_iff _ _).mp hg I Y (T.objects_unit k) y (inductionι G A ≫ p.hom)
  have d : ((I).u g).hom ≫ inductionι G A ≫ t.hom =
      (act C g).map (inductionι G A) ≫ (X.u g).hom ≫ t.hom := by
    rw [← fac,← Category.assoc (inductionι G A),← Category.assoc,eq,
      Functor.map_comp,Category.assoc,Category.assoc,← p.comm_assoc]
  have z : (act C g).map (inductionι G A) ≫ (X.u g).hom ≫ t.hom ≫ inductionπ G A = 0 := by
    have b := T.traceMap_block k a (g*1) (by simpa using ng)
    rw [inductionι,Functor.map_comp,Category.assoc]
    change _ ≫ _ ≫ (inductionAction A g).hom ≫ _ ≫ _ = _
    rw [ι_inductionAction_assoc,inductionπ,← Category.assoc t.hom,
      ← Category.assoc (biproduct.ι _ _),b,zero_comp,comp_zero,comp_zero]
  have u : inductionι G A ≫ t.hom ≫ inductionπ G A = 𝟙 A := T.traceMap_identity k a
  have zero : ((I).u g).hom = 0 := by
    have w := congrArg (fun f => f ≫ inductionπ G A) d
    simp only [Category.assoc,u,z] at w
    change ((I).u g).hom ≫ 𝟙 (I).obj = 0 at w
    rwa [Category.comp_id] at w
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply id_nonzero (𝟙_ C)
  exact ((I).u g).inv_hom_id.symm.trans (by rw [zero,comp_zero])

end Triple
end CatLib.EquivariantObject
