/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:45:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MaximalTannakian
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.Models.FiniteGroupRepresentations.Restriction

/-! # Inflation and the common kernel of a fusion subcategory of Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

abbrev inflate : FDRep k (G ⧸ N) ⥤ FDRep k G := Action.res _ (QuotientGroup.mk' N)

instance : (inflate k N).Monoidal := precomposeMonoidal k (QuotientGroup.mk' N)

def inflateFullyFaithful : (inflate k N).FullyFaithful where
  preimage f := ⟨f.hom, fun q => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact f.comm g⟩

variable [IsAlgClosed k] [CharZero k] [Finite G]
local instance {A : Type u} [Group A] [Finite A] : NeZero (Nat.card A : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

def inflated : ClosedSimpleClasses k (FDRep k G) :=
  FusionImage.classes k (inflate k N) (inflateFullyFaithful k N)

theorem inflated_dim [Fintype (SimpleClass (FDRep k G))] :
    (inflated k N).fpDim = (Nat.card (G ⧸ N) : ℝ) := by
  let := SimpleClass.fintype k (FDRep k (G ⧸ N))
  rw [inflated,FusionImage.fpDim,globalFPDim]

variable {k}

/-- Every fusion subcategory consists of all representations trivial on its
common kernel. Compare dimensions using the tensor automorphisms of the
restricted forgetful functor. -/
theorem exists_inflated (S : ClosedSimpleClasses k (FDRep k G)) :
    ∃ (K : Subgroup G) (_ : K.Normal), S = inflated k K := by
  let := SimpleClass.fintype k (FDRep k G)
  let J := S.property.ι
  let F := underlying J
  let φ : G →* TensorAut F :=
    { toFun := actionAut J
      map_one' := TensorAut.ext fun X =>
        congrArg (fun a => a.asHom.hom) (map_one (Action.ρ (J.obj X)))
      map_mul' := fun g h => TensorAut.ext fun X =>
        congrArg (fun a => a.asHom.hom) (map_mul (Action.ρ (J.obj X)) g h) }
  refine ⟨φ.ker,inferInstance,?_⟩
  have incl : S ≤ inflated k φ.ker := by
    intro i hi
    let X : S.Category := ⟨i.rep,(simpleSupport.rep_iff _ i).mpr hi⟩
    have triv : φ.ker ≤ (Action.ρ i.rep).ker := by
      intro g hg
      have a : φ g = 1 := MonoidHom.mem_ker.mp hg
      apply MonoidHom.mem_ker.mpr
      apply End.ext
      apply InducedCategory.hom_ext
      exact congrArg (fun z : TensorAut F => z.asIso.hom.hom.app X) a
    exact ⟨⟨i.rep.V,QuotientGroup.lift φ.ker (Action.ρ i.rep) triv⟩,⟨Iso.refl _⟩⟩
  by_contra ne
  have lt := strictMono_fpDim (lt_of_le_of_ne incl ne)
  let (X : S.Category) : Projective X :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  have ex := exact_of_all_projective F
  have fiber : IsFiberFunctor k F := ⟨inferInstance,inferInstance,ex.1,ex.2,
    fun X => inferInstanceAs (FiniteDimensional k (J.obj X))⟩
  obtain ⟨H,g,fin,⟨e⟩,E,_⟩ := Tannaka.reconstruct fiber
    (IsMultifusionCategory.semisimple (k := k))
  have le := Nat.card_le_card_of_injective
    (e.symm ∘ φ.range.subtype ∘ QuotientGroup.quotientKerEquivRange φ)
    (e.symm.injective.comp (Subtype.val_injective.comp
      (QuotientGroup.quotientKerEquivRange φ).injective))
  rw [inflated_dim,fpDim,fusionGlobalFPDim_equivalence k E.equiv,globalFPDim] at lt
  exact (not_lt_of_ge le) (by exact_mod_cast lt)

end CatLib.FiniteGroupRepresentations
