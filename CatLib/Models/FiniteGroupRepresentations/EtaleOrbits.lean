/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:08:27 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.TannakianEtale
public import CatLib.Models.FiniteGroupRepresentations.SymmetricUniqueness
public import CatLib.FusionCategory.CondensableAction

/-! # Braided autoequivalence orbits of étale algebras in ordinary Rep(G)

Algebra isomorphism classes use conjugacy of subgroups. Braided
autoequivalence orbits instead use all automorphisms of the group.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory CondensableAlgebraClass
open scoped Pointwise CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {L : Type u} [Group L] [Finite L] [NeZero (Nat.card L : k)]

/-- Restriction along an isomorphism acts on subgroups by preimage. -/
theorem braidedRestriction_cosetClass (e : G ≃* L) (H : Subgroup L) :
    (braidedRestriction k e).condensableClasses (cosetClass k H) =
      cosetClass k (H.comap e.toMonoidHom) := by
  let : MulAction G (L ⧸ H) := MulAction.compHom _ e.toMonoidHom
  let K := H.comap e.toMonoidHom
  have le : K ≤ MulAction.stabilizer G ((1 : L) : L ⧸ H) := by
    intro g hg
    change e g ∈ MulAction.stabilizer L ((1 : L) : L ⧸ H)
    rwa [MulAction.stabilizer_quotient]
  obtain ⟨f⟩ := (FiniteAction.coset_map_iff K).mpr ⟨_,le⟩
  have sub : (braidedRestriction k e).condensableClasses (cosetClass k H) ≤ cosetClass k K := by
    rw [cosetClass, LinearBraidedEquivalence.condensableClasses_of, cosetClass, of_le_of_iff]
    let p : (braidedRestriction k e).equiv.functor.obj (cosetAlgebra k L H).X ⟶
        (cosetAlgebra k G K).X :=
      { hom := (FiniteAction.pullback k f).hom.hom
        comm := fun g => by
          apply InducedCategory.hom_ext
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          funext y
          change a ((e g)⁻¹ • f y) = a (f (g⁻¹ • y))
          rw [f.map_smul,← e.map_inv]
          rfl }
    refine ⟨p,⟨?_,?_⟩⟩
    · apply Action.hom_ext
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl
    · apply Action.hom_ext
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a b
      rfl
  apply sub.eq_or_lt.resolve_right
  intro h
  have lt := strictMono_fpDim h
  let E := (braidedRestriction k e).equiv.functor
  have dim := fusionFPDim_map k E (fun _ _ => (Functor.Monoidal.μIso E _ _).symm)
    (Functor.Monoidal.εIso E).symm (cosetAlgebra k L H).X
  change fusionFPDim k (E.obj (cosetAlgebra k L H).X) < fpDim (cosetClass k K) at lt
  rw [dim,cosetAlgebra,FiniteAction.fpDim, fpDim_cosetClass, show K.index = H.index from
    H.index_comap_of_surjective e.surjective, H.index_eq_card] at lt
  exact lt_irrefl _ lt

local notation "B" => BraidedAutEquivClass k (FDRep k G)

/-- Every braided autoequivalence is realized by restriction along
a group automorphism, up to monoidal natural isomorphism. -/
theorem exists_braidedRestriction (E : LinearBraidedEquivalence k (FDRep k G) (FDRep k G)) :
    ∃ e : MulAut G, E.Isomorphic (braidedRestriction k e) := by
  let P := LinearBraidedEquivalence.refl (k := k) (C := FDRep k G)
  obtain ⟨e,i,hi⟩ := Tannaka.group_unique_compatible E.equiv P.equiv
  let j := Functor.leftUnitor (braidedRestriction k e).equiv.functor
  exact ⟨e,i ≪≫ j,inferInstanceAs (i.hom ≫ j.hom).IsMonoidal⟩

theorem mem_coset_orbit_iff (H K : Subgroup G) :
    cosetClass k K ∈ MulAction.orbit B (cosetClass k H) ↔
      ∃ e : MulAut G, e • H = K := by
  rw [BraidedAutEquivClass.mem_condensable_orbit]
  constructor
  · rintro ⟨E,h⟩
    obtain ⟨e,i⟩ := exists_braidedRestriction k E
    rw [i.condensableClasses,braidedRestriction_cosetClass,Subgroup.comap_equiv_eq_map_symm'] at h
    obtain ⟨g,hg⟩ := (cosetClass_eq_iff k _ _).mp h.symm
    refine ⟨MulDistribMulAction.toMulEquiv G g * e⁻¹,?_⟩
    rw [mul_smul]
    exact hg
  · rintro ⟨e,rfl⟩
    refine ⟨braidedRestriction k e.symm,?_⟩
    rw [braidedRestriction_cosetClass,Subgroup.comap_equiv_eq_map_symm']
    rfl

variable (G)

/-- The orbit classification for a fixed ordinary representation model. -/
def etaleOrbits :
    MulAction.orbitRel.Quotient B (CondensableAlgebraClass k (FDRep k G)) ≃
      SubgroupOrbit (MulAut G) G := by
  let f : Subgroup G → MulAction.orbitRel.Quotient B (CondensableAlgebraClass k (FDRep k G)) :=
    fun H => Quotient.mk _ (cosetClass k H)
  have eq (H K : Subgroup G) : f H = f K ↔ ∃ e : MulAut G, e • K = H := by
    unfold f
    rw [Quotient.eq, MulAction.orbitRel_apply, mem_coset_orbit_iff]
  let F : SubgroupOrbit (MulAut G) G →
      MulAction.orbitRel.Quotient B (CondensableAlgebraClass k (FDRep k G)) :=
    Quotient.lift f (fun H K h => (eq H K).mpr h)
  refine (Equiv.ofBijective F ⟨?_,?_⟩).symm
  · intro x y h
    obtain ⟨H,rfl⟩ := SubgroupOrbit.mk_surjective x
    obtain ⟨K,rfl⟩ := SubgroupOrbit.mk_surjective y
    exact SubgroupOrbit.mk_eq_mk.mpr ((eq H K).mp h)
  · intro y
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨H,rfl⟩ := cosetClass_surjective k a
    exact ⟨SubgroupOrbit.mk _ H,rfl⟩

@[simp] theorem etaleOrbits_mk (H : Subgroup G) :
    etaleOrbits k G (Quotient.mk _ (cosetClass k H)) = SubgroupOrbit.mk (MulAut G) H :=
  (etaleOrbits k G).apply_symm_apply (SubgroupOrbit.mk (MulAut G) H)

end CatLib.FiniteGroupRepresentations

namespace CatLib.LinearBraidedEquivalence
open CategoryTheory FiniteGroupRepresentations
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (E : LinearBraidedEquivalence k C (FDRep k G))

/-- Subgroup automorphism orbits classify étale algebras up to braided
autoequivalence in any presentation of an ordinary representation category. -/
def subgroupOrbits :
    MulAction.orbitRel.Quotient (BraidedAutEquivClass k C) (CondensableAlgebraClass k C) ≃
      SubgroupOrbit (MulAut G) G :=
  E.condensableOrbits.trans (etaleOrbits k G)

theorem subgroup_orbit_iff {x y : CondensableAlgebraClass k C} {H K : Subgroup G}
    (h : E.condensableClasses x = cosetClass k H)
    (j : E.condensableClasses y = cosetClass k K) :
    y ∈ MulAction.orbit (BraidedAutEquivClass k C) x ↔ ∃ e : MulAut G, e • H = K := by
  rw [E.condensable_orbit_iff x y,h,j,mem_coset_orbit_iff]

end CatLib.LinearBraidedEquivalence
