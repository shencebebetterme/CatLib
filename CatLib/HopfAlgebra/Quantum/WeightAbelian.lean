/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:45:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightModule

/-! # The abelian category of integral weight modules

Integral weight projections act naturally on the vector spaces of a
diagram. Finite limits and colimits transport this resolution of the
identity along with the quantum-group action.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] {D : Datum k ι}
variable {J : Type} [SmallCategory J] (F : J ⥤ WeightModule D)
local notation "E" => F ⋙ forget D
local notation "U" => FiniteModuleRep.forget k (Specialized D)
local notation "VV" => (E) ⋙ U

/-- Weight projection on a diagram of underlying vector spaces. -/
def diagramProj (a : ι → ℤ) : (VV) ⟶ (VV) where
  app j := ModuleCat.ofHom ((F.obj j).p.proj a)
  naturality _ _ f := comm (F.map f) a

variable [FinCategory J]

private theorem diagram_total :
    ∃ t : Finset (ι → ℤ), (∀ a ∉ t, diagramProj F a = 0) ∧
      ∑ a ∈ t, diagramProj F a = 𝟙 (VV) := by
  choose t ht he using fun j => (F.obj j).p.projectors.total
  let T := Finset.univ.biUnion t
  have sub (j : J) : t j ⊆ T := Finset.subset_biUnion_of_mem t (Finset.mem_univ j)
  refine ⟨T, fun a ha => NatTrans.ext (funext fun j => ModuleCat.hom_ext
    (ht j a (fun e => ha (sub j e)))), ?_⟩
  apply NatTrans.ext
  funext j
  let P := (evaluation J (ModuleCat.{u} k)).obj j
  change P.map (∑ a ∈ T, diagramProj F a) = 𝟙 _
  rw [Functor.map_sum]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  exact (Finset.sum_subset (sub j) (fun a _ ha => ht j a ha)).symm.trans (he j)

/-- Transport a weight resolution along a linear functor, including
the divided-power shift law for the transported action. -/
def mapProjectors (G : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k) [G.Additive] [G.Linear k]
    (h : Module.Finite k (G.obj (VV))) :
    WeightProjectors D { V := G.obj (VV), finite := h, ρ := FiniteModuleRep.mapDiagramAction (E) G } where
  proj a := (G.map (diagramProj F a)).hom
  orth a b := by
    have e : diagramProj F b ≫ diagramProj F a =
        if b = a then diagramProj F b else 0 := by
      split <;> apply NatTrans.ext <;> funext j <;> apply ModuleCat.hom_ext
      · exact ((F.obj j).p.projectors.orth a b).trans (ite_eq_left ‹_›)
      · exact ((F.obj j).p.projectors.orth a b).trans (ite_eq_right ‹_›)
    have c := congrArg (fun f => (G.map f).hom) e
    rw [G.map_comp] at c
    split at c
    · rw [ite_eq_left ‹_›]
      exact c
    · rw [G.map_zero] at c
      rw [ite_eq_right ‹_›]
      exact c
  total := by
    obtain ⟨t,ht,he⟩ := diagram_total F
    refine ⟨t, fun a ha => ?_, ?_⟩
    · rw [ht a ha, G.map_zero]
      rfl
    · rw [← ModuleCat.hom_sum, ← Functor.map_sum, he, G.map_id]
      rfl
  toral a i := by
    have e : diagramProj F a ≫ FiniteModuleRep.diagramAction (E) (specialize D (torus D i)) =
        weight (D.param i) (a i) • diagramProj F a :=
      NatTrans.ext (funext fun j => ModuleCat.hom_ext ((F.obj j).p.projectors.toral a i))
    have c := congrArg (fun f => (G.map f).hom) e
    rw [G.map_comp, Functor.map_smul] at c
    exact c
  shift a s i n := by
    let A := FiniteModuleRep.diagramAction (E) (dp D s i n)
    have e : (diagramProj F a ≫ A) ≫ diagramProj F (a + displacement D s i n) =
        diagramProj F a ≫ A :=
      NatTrans.ext (funext fun j => ModuleCat.hom_ext ((F.obj j).p.projectors.shift a s i n))
    have c := congrArg (fun f => (G.map f).hom) e
    rw [G.map_comp, G.map_comp] at c
    exact c

attribute [local instance] FiniteModuleRep.lim_additive FiniteModuleRep.lim_linear
  FiniteModuleRep.colim_additive FiniteModuleRep.colim_linear

theorem out_comm {X : FiniteModuleRep k (Specialized D)} (P : WeightProjectors D X)
    {Y : WeightModule D} (f : X ⟶ Y.obj)
    (h : ∀ a, f.hom ≫ ModuleCat.ofHom (Y.p.proj a) = ModuleCat.ofHom (P.proj a) ≫ f.hom) :
    f ∈ homSubmodule (⟨X, _, P.toBasis⟩ : WeightModule D) Y := by
  intro a
  change _ = ModuleCat.ofHom (P.toBasis.proj a) ≫ _
  rw [WeightProjectors.toBasis_proj]
  exact h a

theorem in_comm {Y : FiniteModuleRep k (Specialized D)} (P : WeightProjectors D Y)
    {X : WeightModule D} (f : X.obj ⟶ Y)
    (h : ∀ a, f.hom ≫ ModuleCat.ofHom (P.proj a) = ModuleCat.ofHom (X.p.proj a) ≫ f.hom) :
    f ∈ homSubmodule X (⟨Y, _, P.toBasis⟩ : WeightModule D) := by
  intro a
  change _ ≫ ModuleCat.ofHom (P.toBasis.proj a) = _
  rw [WeightProjectors.toBasis_proj]
  exact h a

abbrev limProjectors : WeightProjectors D (FiniteModuleRep.limitCone (E)).pt :=
  mapProjectors F lim (FiniteModuleRep.limitCone (E)).pt.finite

abbrev colimProjectors : WeightProjectors D (FiniteModuleRep.colimitCocone (E)).pt :=
  mapProjectors F colim (FiniteModuleRep.colimitCocone (E)).pt.finite

/-- The limit carries the weight projections induced on the underlying vector space. -/
def limitCone : Cone F where
  pt := {
    obj := (FiniteModuleRep.limitCone (E)).pt
    Index := (mapProjectors F lim (FiniteModuleRep.limitCone (E)).pt.finite).Index
    p := (mapProjectors F lim (FiniteModuleRep.limitCone (E)).pt.finite).toBasis }
  π := {
    app := fun j => ⟨(FiniteModuleRep.limitCone (E)).π.app j,
      out_comm (limProjectors F) (Y := F.obj j) _ (fun a => (limMap_π (diagramProj F a) j).symm)⟩
    naturality := fun _ _ f => hom_ext ((FiniteModuleRep.limitCone (E)).π.naturality f) }

/-- The lift into the limit is homogeneous since all its components are. -/
def limitConeIsLimit : IsLimit (limitCone F) where
  lift c := ⟨(FiniteModuleRep.limitConeIsLimit (E)).lift ((forget D).mapCone c),
    in_comm (limProjectors F) (X := c.pt) _ fun a => by
    let l := limit.lift _ ((U).mapCone ((forget D).mapCone c))
    change l ≫ limMap (diagramProj F a) = ModuleCat.ofHom (c.pt.p.proj a) ≫ l
    apply limit.hom_ext
    intro j
    dsimp only [l]
    rw [Category.assoc, Category.assoc, limit.lift_π, limMap_π, ← Category.assoc, limit.lift_π]
    exact comm (c.π.app j) a⟩
  fac c j := hom_ext ((FiniteModuleRep.limitConeIsLimit (E)).fac ((forget D).mapCone c) j)
  uniq c m hm := hom_ext ((FiniteModuleRep.limitConeIsLimit (E)).uniq ((forget D).mapCone c)
    m.val (fun j => congrArg Subtype.val (hm j)))

instance forget_preservesFiniteLimits : PreservesFiniteLimits (forget D) where
  preservesFiniteLimits _ _ _ := {
    preservesLimit := fun {F} => preservesLimit_of_preserves_limit_cone
      (limitConeIsLimit F) (FiniteModuleRep.limitConeIsLimit _) }

theorem hasFiniteLimits : HasFiniteLimits (WeightModule D) where
  out _ _ _ := { has_limit := fun F => ⟨⟨limitCone F, limitConeIsLimit F⟩⟩ }

/-- The colimit carries the projections induced on the quotient space. -/
def colimitCocone : Cocone F where
  pt := {
    obj := (FiniteModuleRep.colimitCocone (E)).pt
    Index := (mapProjectors F colim (FiniteModuleRep.colimitCocone (E)).pt.finite).Index
    p := (mapProjectors F colim (FiniteModuleRep.colimitCocone (E)).pt.finite).toBasis }
  ι := {
    app := fun j => ⟨(FiniteModuleRep.colimitCocone (E)).ι.app j,
      in_comm (colimProjectors F) (X := F.obj j) _ (fun a => ι_colimMap (diagramProj F a) j)⟩
    naturality := fun _ _ f => hom_ext ((FiniteModuleRep.colimitCocone (E)).ι.naturality f) }

/-- A map out of a colimit is homogeneous when its restrictions are. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc c := ⟨(FiniteModuleRep.colimitCoconeIsColimit (E)).desc ((forget D).mapCocone c),
    out_comm (colimProjectors F) (Y := c.pt) _ fun a => by
    let l := colimit.desc _ ((U).mapCocone ((forget D).mapCocone c))
    change l ≫ ModuleCat.ofHom (c.pt.p.proj a) = colimMap (diagramProj F a) ≫ l
    apply colimit.hom_ext
    intro j
    dsimp only [l]
    rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, ι_colimMap, Category.assoc,
      colimit.ι_desc]
    exact comm (c.ι.app j) a⟩
  fac c j := hom_ext ((FiniteModuleRep.colimitCoconeIsColimit (E)).fac ((forget D).mapCocone c) j)
  uniq c m hm := hom_ext ((FiniteModuleRep.colimitCoconeIsColimit (E)).uniq ((forget D).mapCocone c)
    m.val (fun j => congrArg Subtype.val (hm j)))

instance forget_preservesFiniteColimits : PreservesFiniteColimits (forget D) where
  preservesFiniteColimits _ _ _ := {
    preservesColimit := fun {F} => preservesColimit_of_preserves_colimit_cocone
      (colimitCoconeIsColimit F) (FiniteModuleRep.colimitCoconeIsColimit _) }

theorem hasFiniteColimits : HasFiniteColimits (WeightModule D) where
  out _ _ _ := { has_colimit := fun F => ⟨⟨colimitCocone F, colimitCoconeIsColimit F⟩⟩ }

/-- The integral weight category is abelian. The forgetful functor
detects the coimage-image isomorphism. -/
instance abelian : Abelian (WeightModule D) := by
  let := hasFiniteLimits (D := D)
  let := hasFiniteColimits (D := D)
  exact abelianOfConservativeFunctor (forget D)

end CatLib.QuantumGroup.Lusztig.WeightModule
