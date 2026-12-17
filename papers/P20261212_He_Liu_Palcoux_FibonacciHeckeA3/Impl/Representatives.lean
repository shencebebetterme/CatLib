/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Endpoints
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Odd
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.TableExchange

/-! # Categorical representatives in Table 1

Here the classes are identified with actual fusion categories. For the
three parabolic rows we give the inducing algebras, specifying the
parabolic, the rank before induction and the full multiplicity vector in
the Hecke category. On the endpoint parabolic we also show that both
Fibonacci factors act regularly. This avoids using a classification of subfactors.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Limits Actions SemisimpleModuleModel Representatives
open scoped goldenRatio Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]

/-- The labeling by module rank together with witnesses for all the
bimodule representatives. At ranks eight and sixteen the two choices
of adjacent parabolic yield the same tensor class. The last clause
specifies the permutation of module classes in the caption. -/
def TableRepresentatives (H : HeckeRules C) (P : Type) [Category.{0} P]
    [FusionCategory ℂ P] : Prop :=
  ∃ e : Row ≃ ↥(moritaClass ℂ C),
    (∀ r x, (e r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x) ∧
    (e .r2).val = (⟨P⟩ : FusionModel.{0,0,0} ℂ).tensorClass ∧
    (∃ (f : Fin 7 ≃ SimpleClass P) (B : Mon P),
      categoryTable ℂ f = HeckeCenter.Exceptional.based ∧ Row.r2.Realizes f ∧
      Nonempty (B.X ≅ (𝟙_ P) ⊞ (f 5).rep) ∧ Nat.card (SimpleClass (RightModules B.X)) = 6 ∧
      BimoduleRepresentative B (e .r4).val) ∧
    InducedRepresentative H .first 2 .r8 (e .r8).val ∧
    InducedRepresentative H .last 2 .r8' (e .r8).val ∧
    (∃ (v : RankTen.Vertices (H.e 18).rep (H.e 21).rep) (D : v.Cells),
      Nonempty (D.algebra.X ≅ RankTen.carrier (H.e 18).rep (H.e 21).rep) ∧
      BimoduleRepresentative D.algebra (e .r10).val) ∧
    EndpointRepresentative H (e .r12).val ∧
    OddRepresentative H .first (e .r16).val ∧
    OddRepresentative H .last (e .r16).val ∧
    (e .r24).val = (⟨C⟩ : FusionModel.{0,0,0} ℂ).tensorClass ∧
    EndpointExchange H

variable (H : HeckeRules C)

namespace Representatives
include H in
theorem regular {e : Row ≃ ↥(moritaClass ℂ C)}
    (rows : ∀ r x, (e r).val = dualClass ℂ C x ↔ r.moduleRank = moduleClassRank x) :
    (e .r24).val = (⟨C⟩ : FusionModel.{0,0,0} ℂ).tensorClass := by
  let := regularLinearModuleCategory (C := C) ℂ
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have ss : ∀ x : C, IsFiniteSemisimple x := IsMultifusionCategory.semisimple (k := ℂ)
  have irr : IsIndecomposableSemisimpleAction (C := C) (M := C) :=
    IsIndecomposableSemisimpleAction.of_simple_generator ss (𝟙_ C) fun j =>
      ⟨j.rep,(ρ_ j.rep).hom,inferInstance⟩
  let M : SemisimpleModuleModel.{0} ℂ C := ⟨C,ss,⟨H.e 0⟩,irr⟩
  exact ((rows .r24 (moduleClass M)).mpr
    ((Nat.card_fin _).symm.trans (Nat.card_congr H.e))).trans
      (M.dualClass_eq (D := ⟨C⟩) (regularMoritaDualEquivalence ℂ C))

end Representatives

namespace HeckeCenter

variable {P : Type} [Category.{0} P] [FusionCategory ℂ P]

/-- The exceptional category and the six other categorical representatives
in Table 1, including both choices of each adjacent induction. -/
theorem table_representatives (p : HeckeCenter P) (seven : NoncommutativeSeven P)
    (H : HeckeRules C) (pu : IsPseudoUnitary C)
    (six : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Cells i.rep))
    (five : ∀ i : SimpleClass P, fusionFPDim ℂ i.rep = 3 + 6*φ →
      Nonempty (AlgebraX5.Cells i.rep)) (classification : Classification C) :
    TableRepresentatives H P := by
  obtain ⟨e,rows⟩ := classification.rows
  have b := p.morita_from_cells seven H pu six
  obtain ⟨h,M,_,hm,⟨t⟩⟩ := p.comparison_at_two H b seven
  obtain ⟨N,f,B,hn,tb,dim,obj,rank,rep⟩ := exceptional_algebra H h hm t p seven five
  obtain ⟨a,b,c,d,g⟩ := restricted_sizes
  let D := RankTen.Path.cells H.e H.unit H.fusion (H.presentation pu).some
  obtain ⟨sep,_,mult⟩ := RankTen.theorem9_1_algebra H.e H.unit H.fusion D
  refine ⟨e,rows,((rows .r2 (moduleClass M)).mpr hm.natCard.symm).trans
      (M.dualClass_eq (D := ⟨P⟩) t),
    ⟨f,B,tb,dim,obj,rank,?_⟩,
    induced H rows hm .first 2 .r8 .r8 rfl a (by decide +kernel),
    induced H rows hm .last 2 .r8' .r8 rfl b (by decide +kernel),
    ⟨_,D,⟨Iso.refl _⟩,of_algebra H rows .r10 .r10 rfl _ sep mult⟩,
    (induced H rows hm .ends 2 .r12 .r12 rfl c (by decide +kernel)).endpoints H,
    (induced H rows hn .first 4 .r16 .r16 rfl d (by decide +kernel)).odd H 9 (by decide)
      (by decide +kernel) rfl (by decide +kernel),
    (induced H rows hn .last 4 .r16' .r16 rfl g (by decide +kernel)).odd H 13 (by decide)
      (by decide +kernel) rfl (by decide +kernel),
    Representatives.regular H rows,h.table_exchange H hm classification⟩
  rw [(rows .r4 (moduleClass N)).mpr hn.natCard.symm]
  exact rep

end HeckeCenter
end CatLib.MoritaClassification
