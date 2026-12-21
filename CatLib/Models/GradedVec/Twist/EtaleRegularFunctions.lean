/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:38:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleTranslations
public import CatLib.Models.GradedVec.Twist.EtaleClassification
public import Mathlib.CategoryTheory.Conj

/-! # Detecting the regular function algebra in a twisted graded center

The degree-one fibre of A(H,F,γ,ε) has dimension [G:H]. Thus any
connected étale algebra with at least |G| copies of the unit after
forgetting the half-braiding is a regular function algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false

section
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

include h n in
/-- All cosets xH support a line of degree 1, so dim A₁ = [G:H]. -/
theorem TwistedEtaleDatum.finrank_one :
    Module.finrank k (P.transferFiber 1) = P.H.index := by
  let e : P.activeCosets 1 ≃ (G ⧸ P.H) :=
    ⟨Subtype.val, fun x => ⟨x,by simp [TwistedEtaleDatum.active]⟩,fun _ => rfl,fun _ => rfl⟩
  rw [(P.coordinates h n 1).finrank_eq,Module.finrank_pi,Fintype.card_congr e,
    Subgroup.index_eq_card,Nat.card_eq_fintype_card]

/-- The dimension of Hom(U(A),𝟙) is the index of the stabilizer H. -/
theorem TwistedEtaleDatum.unitMultiplicity [IsAlgClosed k] :
    Module.finrank k ((P.algebra h n).X.1 ⟶ 𝟙_ (TwistedGradedVec ω h)) = P.H.index := by
  let V := (P.algebra h n).X.1
  let : Simple (𝟙_ (TwistedGradedVec ω h)) := FusionCategory.simpleUnit k
  rw [← simple_hom_finrank_swap k]
  let e := Linear.homCongr k (TwistedGradedVec.lineUnitIso ω h).symm (Iso.refl V)
  exact (e.trans (fromLineLinearEquiv V 1)).finrank_eq.trans (P.finrank_one h n)
end

namespace TwistedGradedVec
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → 𝕜ˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (T : Mon (Center (TwistedGradedVec ω h)))

include n in
/-- A connected étale algebra T with dim Hom(UT,𝟙) ≥ |G| has trivial
stabilizer. Its algebra endomorphisms embed into the grading group. -/
theorem end_embedding_of_unitMultiplicity (et : IsConnectedEtaleAlgebraObject 𝕜 T.X)
    (ge : Fintype.card G ≤ Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ (TwistedGradedVec ω h))) :
    ∃ f : End T →* G, Function.Injective f := by
  obtain ⟨P,⟨e⟩⟩ := exists_etaleDatum h n T et
  let i := (Center.forget (TwistedGradedVec ω h)).mapIso ((Mon.forget _).mapIso e)
  have eq : Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ (TwistedGradedVec ω h)) = P.H.index :=
    (Linear.homCongr 𝕜 i (Iso.refl _)).finrank_eq.trans (P.unitMultiplicity h n)
  rw [eq,← Nat.card_eq_fintype_card,← P.H.index_mul_card] at ge
  have bot : P.H = ⊥ := by
    apply Subgroup.card_eq_one.mp
    have le := Nat.le_of_mul_le_mul_left (ge.trans_eq (mul_one P.H.index).symm)
      (Nat.pos_of_ne_zero P.H.index_ne_zero_of_finite)
    exact le_antisymm le Nat.card_pos
  exact ⟨(P.translationPoint h n bot).comp e.conj.toMonoidHom,
    (P.translationPoint_injective h n bot).comp e.conj.injective⟩

end TwistedGradedVec
end CatLib
