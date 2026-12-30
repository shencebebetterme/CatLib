/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:54:57 +08:00
-/
module

public import CatLib.Modular.WZW.WeylFiltration
public import CatLib.Models.WZW.TiltingQuotient
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Lifting the trace quotient to doubly filtered representations

Every object has a summand that maps isomorphically to its image in
the trace quotient and has both Weyl filtrations. To lift the splitting
we only require faithfulness on morphisms between sums of alcove simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory Limits MonoidalCategory DynkinType DynkinType.LongestAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] Abelian.hasFiniteBiproducts
variable (t : DynkinType) (k : ℕ)
local notation "H" => t.longestAction k
local notation "P" => alcoveProjection t k
private abbrev typeOneEmbedding :=
  (H).alcoveClosure.ι ⋙ (H).balancing.ribbonObjects.ι ⋙ (H).cactus.good.ι
local notation "F" => typeOneEmbedding t k

private theorem bounded_sum {n : ℕ} (v : Fin n → Weight t k) :
    LevelBound ((F).obj (⨁ fun i => (H).alcoveTensor (v i))) := by
  let V := fun i => (H).alcoveTensor (v i)
  let Y := (F).obj (⨁ V)
  have e : Y ≅ ⨁ fun i => (v i).integrableModule := (F).mapBiproduct V
  intro i
  obtain ⟨j,hj⟩ := Weight.exists_projection_ne (Y.obj.p.basis.ne_zero i) _ e
  exact (v j).levelBound.of_proj (by rw [proj_map,QuantumGroup.Lusztig.WeightBasis.proj_basis,
    ite_eq_left rfl]) hj

private theorem projection_reflects_sum {n : ℕ} (v : Fin n → Weight t k)
    {f g : (⨁ fun i => (H).alcoveTensor (v i)) ⟶ (⨁ fun i => (H).alcoveTensor (v i))}
    (e : (P).map f = (P).map g) : f = g := by
  let V := fun i => (H).alcoveTensor (v i)
  have z : (P).map (f-g) = 0 := by rw [Functor.map_sub,e,sub_self]
  apply sub_eq_zero.mp
  apply biproduct.hom_ext
  intro j
  apply biproduct.hom_ext'
  intro i
  rw [zero_comp,comp_zero]
  by_contra hn
  let a := biproduct.ι V i ≫ (f-g) ≫ biproduct.π V j
  have : Simple ((F).obj (V i)) := (v i).simple_integrableModule
  have : Simple ((F).obj (V j)) := (v j).simple_integrableModule
  have : IsIso ((F).map a) := isIso_of_hom_simple (fun z => hn ((F).map_eq_zero_iff.mp z))
  have : IsIso a := isIso_of_fully_faithful (F) a
  have za : (P).map a = 0 := by simp only [a,Functor.map_comp,z,zero_comp,comp_zero]
  exact Simple.not_isZero (alcoveSimple (v i)) (IsZero.of_mono_eq_zero _ za)

/-- The lift can be chosen as an actual summand before semisimplification.
Its inclusion becomes an isomorphism after projection. -/
theorem exists_weyl_retract (X : (H).AlcoveTensors) :
    ∃ (Y : (H).AlcoveTensors) (r : Retract Y X), IsIso ((P).map r.i) ∧
      LevelBound Y.obj.obj.obj ∧ HasBothWeylFiltrations Y.obj.obj.obj := by
  have ss : IsFiniteSemisimple ((P).obj X) := IsMultifusionCategory.semisimple (k := ℂ) _
  obtain ⟨n,s,⟨e⟩⟩ := ss.exists_rep_decomposition
  let v i := (alcoveQuotientLabels t k).symm (s i)
  let V := fun i => (H).alcoveTensor (v i)
  have line (i : Fin n) : (P).obj (V i) ≅ (s i).rep :=
    (alcoveSimpleIso t k (v i)).symm ≪≫ eqToIso (congrArg SimpleClass.rep
      ((alcoveQuotientLabels t k).apply_symm_apply (s i)))
  let u := (P).mapBiproduct V ≪≫ biproduct.mapIso line ≪≫ e.symm
  obtain ⟨i,hi⟩ := (P).map_surjective u.hom
  obtain ⟨p,hp⟩ := (P).map_surjective u.inv
  have ip : i ≫ p = 𝟙 _ := projection_reflects_sum t k v (by
    rw [Functor.map_comp,hi,hp,Iso.hom_inv_id,(P).map_id])
  have b := bounded_sum t k v
  exact ⟨_,⟨i,p,ip⟩,show IsIso ((P).map i) by rw [hi]; infer_instance,b,b.bothFiltrations⟩

/-- Every object of the quotient is represented by a module with both
filtrations. The parameter and the integral grading are unchanged. -/
theorem exists_weyl_lift (X : AlcoveQuotient t k) :
    ∃ Y : (H).AlcoveTensors, HasBothWeylFiltrations Y.obj.obj.obj ∧
      Nonempty ((P).obj Y ≅ X) := by
  obtain ⟨Y,r,i,_,h⟩ := exists_weyl_retract t k X.as
  exact ⟨Y,h,⟨asIso ((P).map r.i)⟩⟩

/-- The part of the generated category with both filtrations. -/
def doublyFiltered : ObjectProperty (H).AlcoveTensors :=
  fun X => HasBothWeylFiltrations X.obj.obj.obj

local notation "D" => doublyFiltered t k
local notation "A" => AlcoveTensors (t.longestAction k)

abbrev filteredProjection := (D).ι ⋙ (P)

instance filteredProjection_essSurj : (filteredProjection t k).EssSurj where
  mem_essImage X := by
    obtain ⟨Y,b,e⟩ := exists_weyl_lift t k X
    exact ⟨⟨Y,b⟩,e⟩

/-- The trace is restricted from the original modules, with no assumption
about tensor closure of the class carrying the two filtrations. -/
def filteredTrace : CyclicTrace ℂ (D).FullSubcategory (𝟙_ (A) ⟶ 𝟙_ (A)) where
  tr X := (((H).alcoveRibbon.toBraidingTwist.toPivotal.cyclicTrace ℂ).tr X.obj).comp
    ((D).ι.mapLinearMap ℂ)
  cyclic f g := ((H).alcoveRibbon.toBraidingTwist.toPivotal.cyclicTrace ℂ).cyclic f.hom g.hom

theorem filteredTrace_relation :
    (filteredTrace t k).relation = (filteredProjection t k).homRel := by
  funext X Y f g
  apply propext
  change _ ↔ (P).map f.hom = (P).map g.hom
  rw [CategoryTheory.Quotient.functor_map_eq_iff]
  exact ⟨fun e u => e ((D).homMk u),fun e u => e u.hom⟩

/-- The trace radical quotient of the doubly filtered part gives the same
linear category. The comparison on morphisms simply forgets the proof
of the filtrations. -/
def filteredComparison : (filteredTrace t k).Quot ⥤ AlcoveQuotient t k :=
  CategoryTheory.Quotient.lift _ (filteredProjection t k) fun _ _ f g e =>
    ((filteredProjection t k).homRel_iff f g).mp ((filteredTrace_relation t k) ▸ e)

private theorem quotient_equivalence {C E : Type*} [Category* C] [Category* E]
    (L : C ⥤ E) [L.Full] [L.EssSurj] (r : HomRel C) (e : r = L.homRel)
    (hr : ∀ (x y : C) (f g : x ⟶ y), r f g → L.map f = L.map g) :
    (CategoryTheory.Quotient.lift r L hr).IsEquivalence := by
  subst r
  infer_instance

instance filteredComparison_equivalence : (filteredComparison t k).IsEquivalence :=
  quotient_equivalence _ _ (filteredTrace_relation t k) _

instance filteredComparison_additive : (filteredComparison t k).Additive where
  map_add := by rintro _ _ ⟨_⟩ ⟨_⟩; rfl

instance filteredComparison_linear : (filteredComparison t k).Linear ℂ where
  map_smul := by rintro _ _ ⟨_⟩ _; rfl

end CatLib.WZW
