/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:13:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinEmbedding
public import CatLib.Models.GradedVec.Twist.EtaleClassification
public import CatLib.FusionCategory.CondensableOrder
public import CatLib.Models.GradedVec.Twist.TwinUnitary

/-! # Isomorphisms and the embedding order of condensable algebras

Gai, Schäfer-Nameki and Warman, *Twin Algebras*, Lemma II.5,
Corollary II.6 and Proposition II.11, https://arxiv.org/abs/2605.31602.

The paper identifies changes of basis before stating II.5. We retain the
cochain c explicitly. With right transport, the two scalars in the source
frame are Γ_x(a,b)γ(x⁻¹ax,x⁻¹bx) and θ_a(t,x)R(x⁻¹tx,x⁻¹ax)/θ_a(x,x⁻¹tx).
The new stabilizer and support are xHx⁻¹ and xFx⁻¹.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P D : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

section
variable {P D} {x y : G} {c : G → ℂˣ}

theorem BlockEmbedding.card_le (e : P.BlockEmbedding D x y c) :
    Nat.card D.H ≤ Nat.card P.H ∧ Nat.card P.F ≤ Nat.card D.F := by
  constructor
  · simpa only [card_stabilizerAt] using Subgroup.card_le_of_le e.stabilizer
  · simpa only [card_supportAt] using Subgroup.card_le_of_le e.support

theorem card_le_of_hom (m : P.algebra h n ⟶ D.algebra h n) :
    Nat.card D.H ≤ Nat.card P.H ∧ Nat.card P.F ≤ Nat.card D.F := by
  obtain ⟨_,_,e⟩ := exists_targetBlock m
  exact e.card_le

/-- Both block counts and block support sizes are invariants of the algebra. -/
theorem card_eq_of_iso (i : P.algebra h n ≅ D.algebra h n) :
    Nat.card P.H = Nat.card D.H ∧ Nat.card P.F = Nat.card D.F :=
  ⟨le_antisymm (card_le_of_hom h n i.inv).1 (card_le_of_hom h n i.hom).1,
   le_antisymm (card_le_of_hom h n i.hom).2 (card_le_of_hom h n i.inv).2⟩

/-- Equality of both subgroups in a block comparison makes the associated
central algebra map invertible, since FPdim = [G:H]|F|. -/
def BlockEmbedding.iso (e : P.BlockEmbedding D x 1 c)
    (st : D.H = P.stabilizerAt x) (su : D.F = P.supportAt x) :
    P.algebra h n ≅ D.algebra h n := by
  let f := e.hom h n
  have dim : fusionFPDim ℂ (P.algebra h n).X = fusionFPDim ℂ (D.algebra h n).X := by
    change fusionFPDim ℂ (P.centerObject h n) = fusionFPDim ℂ (D.centerObject h n)
    rw [P.fpDim,D.fpDim,Subgroup.index_eq_card_div,Subgroup.index_eq_card_div,st,su,
      card_stabilizerAt,card_supportAt]
  let := (P.connectedEtale h n).isIso_of_fpDim (D.connectedEtale h n) f.hom dim
  exact Mon.mkIso' (M := (P.algebra h n).X) (N := (D.algebra h n).X) (asIso f.hom)

end

/-- Lemma II.5. Two condensable algebras are isomorphic precisely when
their stabilizers and supports are conjugate by the same x, with both
the products and the actions intertwined by a single change of bases c. -/
theorem iso_iff_conjugate : Nonempty (P.algebra h n ≅ D.algebra h n) ↔
    ∃ x c, D.H = P.stabilizerAt x ∧ D.F = P.supportAt x ∧ P.BlockEmbedding D x 1 c := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨x,c,e⟩ := (P.hom_iff_blockEmbedding D h n).mp ⟨i.hom⟩
    obtain ⟨s,u⟩ := card_eq_of_iso h n i
    have st := e.stabilizer
    have su := e.support
    rw [D.stabilizerAt_one] at st
    rw [D.supportAt_one] at su
    exact ⟨x,c,Subgroup.eq_of_le_of_card_ge st (by rw [card_stabilizerAt,s]),
      (Subgroup.eq_of_le_of_card_ge su (by rw [card_supportAt,u])).symm,e⟩
  · rintro ⟨x,c,st,su,e⟩
    exact ⟨e.iso h n st su⟩

/-- For U(1)-valued data the change of bases in II.5 can be taken
in U(1). This follows from the product equations and finiteness of F. -/
theorem iso_iff_unitary_conjugate (u : IsUnitaryAssociator ω)
    (p : P.IsUnitary) (d : D.IsUnitary) :
    Nonempty (P.algebra h n ≅ D.algebra h n) ↔
      ∃ (x : G) (c : G → ℂˣ), (∀ a, ‖(c a : ℂ)‖ = 1) ∧ D.H = P.stabilizerAt x ∧
        D.F = P.supportAt x ∧ P.BlockEmbedding D x 1 c := by
  rw [P.iso_iff_conjugate D h n]
  constructor
  · rintro ⟨x,c,s,t,e⟩
    obtain ⟨c',unit,e'⟩ := e.exists_unitary u p d
    exact ⟨x,c',unit,s,t,e'⟩
  · rintro ⟨x,c,_,s,t,e⟩
    exact ⟨x,c,s,t,e⟩

/-- Corollary II.6. For Lagrangian algebras only H and γ need be compared.
The equation for the action follows from braided commutativity. -/
theorem lagrangian_iso_iff_conjugate (p : P.F = P.H) (d : D.F = D.H) :
    Nonempty (P.algebra h n ≅ D.algebra h n) ↔
      ∃ x c, D.H = P.stabilizerAt x ∧ P.MatchesProduct D x 1 c := by
  rw [P.iso_iff_conjugate D h n]
  constructor
  · rintro ⟨x,c,s,_,e⟩
    exact ⟨x,c,s,e.product⟩
  · rintro ⟨x,c,s,e⟩
    have eq : P.supportAt x = D.H := by rw [s,supportAt,stabilizerAt,p]
    exact ⟨x,c,s,d.trans eq.symm,e.embedding (by rw [eq,supportAt_one,d])
      (by rw [stabilizerAt_one,eq])⟩

/-- The point of the embedding poset represented by A(H,F,γ,ε). -/
def algebraClass : CondensableAlgebraClass ℂ (Center (TwistedGradedVec ω h)) :=
  CondensableAlgebraClass.of (P.connectedEtale h n)

/-- Proposition II.11. The order on isomorphism classes is detected by
one block, allowing both inclusions simultaneously, H' ≤ xHx⁻¹ and xFx⁻¹ ≤ F'. -/
theorem le_iff_blockEmbedding : P.algebraClass h n ≤ D.algebraClass h n ↔
    ∃ x c, P.BlockEmbedding D x 1 c := by
  rw [← P.hom_iff_blockEmbedding D h n,algebraClass,algebraClass,
    CondensableAlgebraClass.of_le_of_iff]
  exact ⟨fun ⟨f,_⟩ => ⟨Mon.ofHom (A := (P.algebra h n).X) (B := (D.algebra h n).X) f⟩,
    fun ⟨f⟩ => ⟨f.hom,f.isMonHom_hom⟩⟩

/-- The two elementary strict inclusions (II.36) and (II.37) give proper
embeddings. Products are restricted to F × F and actions to H' × F. -/
theorem lt_of_restriction
    (step : (P.H = D.H ∧ P.F < D.F) ∨ (D.H < P.H ∧ P.F = D.F))
    (prod : ∀ a b, a ∈ P.F → b ∈ P.F → P.mulCoeff a b = D.mulCoeff a b)
    (act : ∀ t a, t ∈ D.H → a ∈ P.F → P.transportCoeff t a = D.transportCoeff t a) :
    P.algebraClass h n < D.algebraClass h n := by
  obtain ⟨sub,le⟩ : D.H ≤ P.H ∧ P.F ≤ D.F := step.elim
    (fun e => ⟨e.1.ge,e.2.le⟩) (fun e => ⟨e.1.le,e.2.le⟩)
  refine lt_of_le_not_ge ((P.le_iff_blockEmbedding D h n).mpr
    ⟨1,_,P.embedding_of_restriction D n sub le prod act⟩) ?_
  intro back
  obtain ⟨_,_,e⟩ := (D.le_iff_blockEmbedding P h n).mp back
  exact step.elim (fun z => z.2.ne (Subgroup.eq_of_le_of_card_ge le e.card_le.2))
    (fun z => z.1.ne (Subgroup.eq_of_le_of_card_ge sub e.card_le.1))

/-- All embeddings A(H,F) → A(F,F) are conjugate by automorphisms of
the target. Hence counting ambient algebras does not overcount this extension. -/
theorem coverExtension (m : P.algebra h n ⟶ P.cover.algebra h n) :
    ∃ i : P.cover.algebra h n ≅ P.cover.algebra h n, P.inclusion h n ≫ i.hom = m := by
  obtain ⟨x,c,e,rfl⟩ := exists_blockHom m
  have su := e.support
  rw [supportAt_one] at su
  have s : P.cover.F = P.supportAt x :=
    (Subgroup.eq_of_le_of_card_ge su (by rw [card_supportAt]; exact le_rfl)).symm
  have prod : P.cover.MatchesProduct P.cover x 1 c := e.product
  have ext := prod.embedding e.support (by rw [stabilizerAt_one]; exact s.le)
  refine ⟨ext.iso h n s s,hom_ext_one _ ?_⟩
  intro a v
  exact (ext.sectionMap_at_one h n (P.coverInclusion a v)).trans
    (e.sectionMap_at_one h n v).symm

end CatLib.TwistedEtaleDatum
