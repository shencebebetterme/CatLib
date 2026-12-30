/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:28:57 +08:00
-/
module

public import CatLib.Modular.ActionLift

/-! # Equations for the multiplication law of data lifts

Fix a solution for each permutation, independently. For each pair compare
the composite tensorator to the one chosen for the product by a gauge ideal.
Properness of all these ideals is precisely multiplicativity on classes.
This tests the first two stages of lifting without computing an
autoequivalence group. The remaining third obstruction must vanish for
the same family of solutions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]

namespace LinearBraidedEquivalence

variable {D : Type*} [Category* D] [BraidedFusionCategory k D]
    (U V : LinearBraidedEquivalence k C D)
    (l : SimpleClass.equivOfEquivalence U.equiv = SimpleClass.equivOfEquivalence V.equiv)

/-- Compare on the second functor by transporting the first comparison
along a linear isomorphism determined by the common labels. -/
def comparisonIdeal :=
  letI := finite_end k V.equiv.functor
  let e := SimpleClass.isoOfLabels (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) U.equiv V.equiv l
  let x : TensoratorSpace U.equiv.functor := ⟨_,U.braided.toMonoidal,rfl⟩
  gaugeIdeal k (TensoratorSpace.transport x e).val (tensorator _ V.braided.toMonoidal)

theorem isomorphic_iff_proper : U.Isomorphic V ↔ U.comparisonIdeal V l ≠ ⊤ := by
  let := finite_end k V.equiv.functor
  let e := SimpleClass.isoOfLabels (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) U.equiv V.equiv l
  let x : TensoratorSpace U.equiv.functor := ⟨_,U.braided.toMonoidal,rfl⟩
  have a := TensoratorSpace.compatible_transport x e
  refine Iff.trans ?_ (compatible_iff_proper k (TensoratorSpace.transport x e).val
    (tensorator _ V.braided.toMonoidal))
  constructor
  · rintro ⟨f,h⟩
    have b : Compatible x.val (tensorator _ V.braided.toMonoidal) f :=
      fun X Y => @NatTrans.IsMonoidal.tensor _ _ _ _ _ _ U.equiv.functor V.equiv.functor f.hom
        U.braided.toLaxMonoidal V.braided.toLaxMonoidal h X Y
    exact ⟨_,a.symm.trans b⟩
  · rintro ⟨f,b⟩
    exact ⟨e ≪≫ f,Compatible.isMonoidal (a.trans b)⟩

end LinearBraidedEquivalence

namespace ModularDataEquiv

variable {r : RibbonStructure C} (e : ModularDataEquiv k r r)

/-- The two-cochains on the prescribed linear model passing the
associativity, invertibility and crossing tests. -/
abbrev Solutions := BraidedSolution k e.linearEquivalence.functor

def model (x : e.Solutions) : LinearBraidedEquivalence k C C :=
  LinearBraidedEquivalence.ofStructure k e.linearEquivalence
    (BraidedSolution.structureOf k _ (e.unit_image _ e.linearEquivalence_labels) x)

/-- The induced class, in the subgroup of classes respecting the ribbon. -/
def solutionClass (x : e.Solutions) : r.autoSubgroup k :=
  ((r.fiberEquivLiftClass e).symm (e.classOfSolution _ e.linearEquivalence_labels x)).val

theorem solutionClass_image (x : e.Solutions) :
    r.autoToData k (e.solutionClass x) = e :=
  ((r.fiberEquivLiftClass e).symm (e.classOfSolution _ e.linearEquivalence_labels x)).property

theorem exists_solutionClass (a : r.autoSubgroup k) (h : r.autoToData k a = e) :
    ∃ x, e.solutionClass x = a := by
  obtain ⟨x,hx⟩ := e.classOfSolution_surjective _ e.linearEquivalence_labels
    (r.fiberEquivLiftClass e ⟨a,h⟩)
  exact ⟨x,congrArg Subtype.val ((r.fiberEquivLiftClass e).symm_apply_eq.mpr hx)⟩

section
variable {G : Type*} [Group G] (ρ : G →* ModularDataEquiv k r r)
  (x : ∀ g, (ρ g).Solutions)

theorem productLabels (g h : G) :
    SimpleClass.equivOfEquivalence (((ρ h).model (x h)).trans ((ρ g).model (x g))).equiv =
      SimpleClass.equivOfEquivalence ((ρ (g*h)).model (x (g*h))).equiv := by
  apply Equiv.ext
  intro i
  refine (SimpleClass.equivOfEquivalence_trans ((ρ h).model (x h)).equiv ((ρ g).model (x g)).equiv i).trans ?_
  change SimpleClass.equivOfEquivalence (ρ g).linearEquivalence
      (SimpleClass.equivOfEquivalence (ρ h).linearEquivalence i) =
    SimpleClass.equivOfEquivalence (ρ (g*h)).linearEquivalence i
  rw [linearEquivalence_labels,linearEquivalence_labels,linearEquivalence_labels,map_mul]
  rfl

/-- A separate gauge ideal for each multiplication, with the same
pointwise solutions used in every product. -/
def productIdeal (g h : G) :=
  (((ρ h).model (x h)).trans ((ρ g).model (x g))).comparisonIdeal
    ((ρ (g*h)).model (x (g*h))) (productLabels ρ x g h)

theorem productIdeal_proper_iff (g h : G) :
    productIdeal ρ x g h ≠ ⊤ ↔ (ρ (g*h)).solutionClass (x (g*h)) =
      (ρ g).solutionClass (x g) * (ρ h).solutionClass (x h) := by
  unfold productIdeal
  rw [← LinearBraidedEquivalence.isomorphic_iff_proper, ← BraidedAutEquivClass.of_eq_iff,
    Subtype.ext_iff]
  exact eq_comm

/-- The single-permutation ideals only need to be tested on generators. -/
theorem pointwise_iff_generators (S : Set G) (span : Subgroup.closure S = ⊤) :
    Pointwise ρ ↔ ∀ g ∈ S, (ρ g).liftIdeal ≠ ⊤ := by
  refine ⟨fun h g _ => h g, fun h => (pointwise_iff ρ).mpr ?_⟩
  have sub : Subgroup.closure S ≤ (r.autoToData k).range.comap ρ :=
    (Subgroup.closure_le _).mpr fun g hg =>
      (r.mem_range_autoToData _).mpr ((ρ g).lifts_iff_liftIdeal.mpr (h g hg))
  exact fun g => sub (by rw [span]; trivial)

/-- After choosing solutions, test the product ideals with the first
argument restricted to generators and the identity. Including the identity
also handles the empty generating set of a trivial group. -/
theorem productIdeals_iff_generators (S : Set G) (span : Subgroup.closure S = ⊤) :
    (∀ g h, productIdeal ρ x g h ≠ ⊤) ↔
      ∀ g ∈ insert 1 S, ∀ h, productIdeal ρ x g h ≠ ⊤ := by
  let f (g : G) := (ρ g).solutionClass (x g)
  refine ⟨fun u g _ => u g, fun h g => ?_⟩
  have m (a : G) (ha : a ∈ insert 1 S) (b : G) : f (a*b) = f a * f b :=
    (productIdeal_proper_iff ρ x a b).mp (h a ha b)
  suffices ∀ b, f (g*b) = f g * f b from
    fun b => (productIdeal_proper_iff ρ x g b).mpr (this b)
  have hg : g ∈ Subgroup.closure S := by rw [span]; trivial
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact m a (Set.mem_insert_of_mem _ ha)
  | one => exact m 1 (Set.mem_insert _ _)
  | mul a b _ _ ha hb =>
      intro c
      rw [mul_assoc, ha, hb, ha, mul_assoc]
  | inv a _ ha =>
      intro b
      apply mul_left_cancel (a := f a)
      rw [← ha, mul_inv_cancel_left, ← mul_assoc, ← ha, mul_inv_cancel,
        ← m 1 (Set.mem_insert _ _) b, one_mul]

abbrev MultiplicativeSolutions :=
  {x : ∀ g, (ρ g).Solutions // ∀ g h, productIdeal ρ x g h ≠ ⊤}

variable {ρ}

/-- Assemble the classes without any additional choice of multiplication data. -/
def classLiftOfSolutions (s : MultiplicativeSolutions ρ) : ClassLift ρ :=
  ⟨MonoidHom.mk' (fun g => (ρ g).solutionClass (s.val g))
      (fun g h => (productIdeal_proper_iff ρ s.val g h).mp (s.property g h)),
    DFunLike.ext _ _ fun g => (ρ g).solutionClass_image (s.val g)⟩

theorem classLiftOfSolutions_surjective :
    Function.Surjective (classLiftOfSolutions (ρ := ρ)) := by
  intro τ
  choose x hx using fun g => (ρ g).exists_solutionClass (τ.val g) (DFunLike.congr_fun τ.property g)
  have h (a b : G) : productIdeal ρ x a b ≠ ⊤ := by
    rw [productIdeal_proper_iff, hx, hx, hx, map_mul]
  exact ⟨⟨x,h⟩,Subtype.ext (DFunLike.ext _ _ hx)⟩

/-- The quotient by pointwise gauge, with no further kernel conjugacy,
recovers the actual homomorphisms into autoequivalence classes. -/
theorem classLiftOfSolutions_eq_iff (s t : MultiplicativeSolutions ρ) :
    classLiftOfSolutions s = classLiftOfSolutions t ↔ ∀ g,
      (let F := (ρ g).linearEquivalence.functor
       letI := F.additive_of_preserves_binary_products
       letI := finite_end k F
       gaugeIdeal k (s.val g).val (t.val g).val ≠ ⊤) := by
  rw [Subtype.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun g => ?_
  change (ρ g).solutionClass (s.val g) = (ρ g).solutionClass (t.val g) ↔ _
  refine Iff.trans ?_ ((ρ g).classOfSolution_eq_iff_proper _
    (ρ g).linearEquivalence_labels (s.val g) (t.val g))
  rw [Subtype.ext_iff,Subtype.ext_iff]
  exact Iff.rfl

theorem classLift_iff_equations :
    Nonempty (ClassLift ρ) ↔ ∃ x : ∀ g, (ρ g).Solutions, ∀ g h, productIdeal ρ x g h ≠ ⊤ :=
  ⟨fun ⟨τ⟩ => nonempty_subtype.mp ⟨(classLiftOfSolutions_surjective τ).choose⟩,
   fun h => Nonempty.map classLiftOfSolutions (nonempty_subtype.mpr h)⟩

end

/-- All choices at the first two stages are described by cochains and
ideals. Coherence is tested on the resulting homomorphism. -/
theorem actionLifts_iff_equations {G : Type (max u v)} [Group G]
    (ρ : G →* ModularDataEquiv k r r) :
    ActionLifts ρ ↔ ∃ s : MultiplicativeSolutions ρ,
      BraidedAutEquivClass.obstruction₃ (braidedClasses (classLiftOfSolutions s)) = 0 := by
  rw [actionLifts_iff_obstruction₃]
  constructor
  · rintro ⟨τ,z⟩
    obtain ⟨s,rfl⟩ := classLiftOfSolutions_surjective τ
    exact ⟨s,z⟩
  · rintro ⟨s,z⟩
    exact ⟨_,z⟩

end ModularDataEquiv
end CatLib
