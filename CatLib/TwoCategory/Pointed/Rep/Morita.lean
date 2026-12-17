/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:50:15 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Induction
public import CatLib.TwoCategory.Modules.Embedding
public import CatLib.TwoCategory.Reconstruction
public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraIso
public import CatLib.TensorCategory.Module.AlgebraMorita

/-! # Changing a subgroup presentation and the higher Morita comparison

A change of simple basepoint translates the subgroup by conjugation.
The new multiplication cochain is recovered from its internal end.
Equivalent induced modules yield actual inverse bimodules of the two
algebras. Independently, any one induced module generates the entire
bicategory by 2-condensation. This gives a second delooping presentation
by the group-theoretical category of endobimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Rep
open CategoryTheory MonoidalCategory GradedVec.SubgroupAlgebra
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "T" => TwistedGradedVec ω hω
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω
local notation "I" => induce hω H ψ hψ

/-- A coboundary change scales the homogeneous algebra basis by `s`
and induces an equivalence by restriction of scalars. -/
def rescale (φ : H → H → kˣ) (hφ : IsSubgroupAlgebraCochain ω H φ)
    (s : H → kˣ) (hs : ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b) :
    Bicategory.Equivalence (I) (induce hω H φ hφ) :=
  ModCat.ofModuleEquivalence (rightModulesEquivalence
    (isoOfRescaling H (Set.toFinite _) hω ψ φ hψ hφ s hs))

/-- A bicategorical equivalence is exactly the existence of a pair of
mutually inverse internal bimodules over the two subgroup algebras. -/
theorem equivalent_iff_morita (K : Subgroup G) (q : K → K → kˣ)
    (hq : IsSubgroupAlgebraCochain ω K q) :
    Nonempty (Bicategory.Equivalence (I) (induce hω K q hq)) ↔
      AlgebraMoritaEquivalent (A) (algebra K (Set.toFinite _) q hq hω) :=
  (ModCat.equivalent_iff _ _).trans (algebraMoritaEquivalent_iff _ _).symm

/-- At the basepoint `g • [A]` the internal endomorphism algebra is a
twisted subgroup algebra over `gHg⁻¹`. Its cochain is chosen by
reconstruction and need not agree with a prescribed cochain there. -/
theorem conjugate_morita_iff (K : Subgroup G) :
    (∃ g : G, K = H.map (MulAut.conj g).toMonoidHom) ↔
      ∃ (q : K → K → kˣ) (hq : IsSubgroupAlgebraCochain ω K q),
        AlgebraMoritaEquivalent (A) (algebra K (Set.toFinite _) q hq hω) := by
  constructor
  · rintro ⟨g, hg⟩
    let := TwistedGradedVec.simpleAction ω hω (I).carrier
    let b := basepoint hω H ψ hψ
    have eq : MulAction.stabilizer G (g • b) = K :=
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj g b).trans
        ((congrArg (fun S : Subgroup G => S.map (MulAut.conj g).toMonoidHom)
          (stabilizer hω H ψ hψ)).trans hg.symm)
    have lift := exists_induction hω (I) (simple_induce hω H ψ hψ) (g • b)
    dsimp only at lift
    rw [eq] at lift
    obtain ⟨q, hq, e⟩ := lift
    exact ⟨q, hq, (equivalent_iff_morita hω H ψ hψ K q hq).mp e⟩
  · rintro ⟨q, hq, e⟩
    exact conjugate hω H ψ hψ K q hq ((equivalent_iff_morita hω H ψ hψ K q hq).mpr e).some

/-- Every module is a single 2-condensation of the induced object.
First condense onto the regular object using its simple identity, then
use the separator construction for the given target. -/
theorem condenses (M : Rep hω) : Nonempty (Condensation (I) M) := by
  let R := ModCat.regular k T
  let : SimpleObject (I) := simple_induce hω H ψ hψ
  let : SimpleObject R := (ModCat.simple_regular_iff k T).mpr (FusionCategory.simpleUnit k)
  obtain ⟨f, hf⟩ := (ModCat.linked_regular k T (I)).symm
  let := HasAdjoints.isLeftAdjoint f
  let a := Bicategory.Adjunction.ofIsLeftAdjoint f
  let := counit_isSplitEpi k a hf
  let c : Condensation (I) R := ⟨f, _, ⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩
  exact ⟨c.comp (ModCat.regular_condenses k T M).some⟩

/-- The delooping of the group-theoretical category embeds by relative
tensor product. This is a local equivalence and generates by condensations. -/
def embedding : CondensationEmbedding
    (MonoidalSingleObj (GroupTheoreticalCategory hω H ψ hψ)) (Rep hω) where
  functor := deloopAt (I) (loops hω H ψ hψ).functor
  onHom _ _ := inferInstanceAs (loops hω H ψ hψ).functor.IsEquivalence
  condenses M := ⟨MonoidalSingleObj.star _, condenses hω H ψ hψ M⟩

theorem generates : Generates (I) := (embedding hω H ψ hψ).generates

/-- The functor `M ↦ Hom(I,M)` induces equivalences on all hom categories. -/
theorem locallyEquivalent (M N : Rep hω) :
    ((Comparison.pseudofunctor (I) k).mapFunctor M N).IsEquivalence :=
  Comparison.locallyEquivalent k (generates hω H ψ hψ) M N

/-- If all 2-condensation monads split, the comparison is also essentially
surjective. The acting category is tensor equivalent to `C(G,ω,H,ψ)`
via `loops` and `loopsMonoidal`. -/
def reconstruction (split : IsCondensationComplete (Rep hω)) :
    Biequivalence (Rep hω) (ModCat.{u+1,u+1} k (EndMonoidal (I))) :=
  Comparison.reconstructionOfSplittings.{u+1,u+1,u+2,u} k (generates hω H ψ hψ) split

end CatLib.TwoCategory.Pointed.Rep
