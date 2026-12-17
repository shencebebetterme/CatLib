/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:11:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinMapRecovery

/-! # Classification of maps between section algebras

A central algebra morphism A(P) → A(D) is specified by a source block
over the target identity and compatible line scalars. In particular,
the embedding order allows the independent changes H' ≤ H and F ≤ F'
after conjugation and change of bases. See *Twin Algebras*, II.5 and II.11.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical MonObj
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    {P D : TwistedEtaleDatum ω} {a b x y t : G} {c : G → kˣ}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "rc" => rightConjugation
local notation "θ" => doubleTheta ω

variable [Fintype G] {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω}
    (m : P.algebra h n ⟶ D.algebra h n)

variable {m}

/-- Equivariance of the map on primitive idempotents forces
yD.Hy⁻¹ ≤ xP.Hx⁻¹. -/
theorem LiesOver.stabilizer (l : LiesOver m x y) :
    D.stabilizerAt y ≤ P.stabilizerAt x := by
  intro t ht
  rw [mem_stabilizerAt,show rc x t = x⁻¹*(t*x) by simp [rightConjugation,mul_assoc],
    ← QuotientGroup.eq]
  by_contra ne
  let d := P.blockIdempotent n (QuotientGroup.mk (t*x))
  have z : d.val x = 0 := ite_eq_right ne
  have nz : d.val (t*x) ≠ 0 := by
    simp only [d,blockIdempotent,ite_true]
    exact (P.γ 1 1)⁻¹.ne_zero
  apply (l.translate t).nonzero d nz
  rw [show t*y=y*rc y t by simp [rightConjugation,mul_assoc],
    (fiberMap m 1 d).property.2 y (rc y t) ht,l _ d z,mul_zero]

/-- Each nonzero source line survives over the specified target block. -/
theorem LiesOver.support (l : LiesOver m x y) :
    P.supportAt x ≤ D.supportAt y := by
  intro a ha
  obtain ⟨v,hv⟩ := P.exists_value h ha 1
  by_contra ne
  exact l.nonzero v (by rw [hv]; exact one_ne_zero) ((fiberMap m a v).property.1 y ne)

theorem LiesOver.embedding (l : LiesOver m x y)
    (eq : ∀ a (v : P.transferFiber a), (fiberMap m a v).val y = (c a : k) * v.val x) :
    P.BlockEmbedding D x y c := by
  refine ⟨l.stabilizer,l.support,?_,?_⟩
  · intro a b ha hb
    obtain ⟨v,hv⟩ := P.exists_value h ha 1
    obtain ⟨w,hw⟩ := P.exists_value h hb 1
    have e := eq _ (P.sectionProduct h rfl v w)
    rw [fiberMap_mul] at e
    change (D.blockProduct a b y : k) * (fiberMap m a v).val y * (fiberMap m b w).val y =
      (c (a*b) : k) * ((P.blockProduct a b x : k) * v.val x * w.val x) at e
    rw [eq,eq,hv,hw,mul_one,mul_one,mul_one,mul_one] at e
    apply Units.ext
    simp only [Units.val_mul]
    rw [mul_comm (P.blockProduct _ _ _ : k),← e]
    ac_rfl
  · intro a t ha ht
    obtain ⟨v,hv⟩ := P.exists_value h ha 1
    have p := ConjugationAction.target_eq a t
    have e := eq _ (P.translate h t p v)
    rw [fiberMap_translate,D.translate_at h p ht,P.translate_at h p (l.stabilizer ht),eq,
      hv,mul_one,mul_one] at e
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,mul_comm (c a : k),e,mul_comm]

theorem LiesOver.exists_embedding (l : LiesOver m x y) :
    ∃ c, P.BlockEmbedding D x y c := by
  obtain ⟨c,eq⟩ := l.coefficients
  exact ⟨c,l.embedding eq⟩

variable (m)

/-- Every morphism equals the explicit section map attached to one block. -/
theorem exists_blockHom : ∃ (x : G) (c : G → kˣ) (e : P.BlockEmbedding D x 1 c), m = e.hom h n := by
  obtain ⟨x,l⟩ := exists_liesOver m 1
  obtain ⟨c,eq⟩ := l.coefficients
  let e := l.embedding eq
  exact ⟨x,c,e,hom_ext_one m (fun _ v => (eq _ v).trans (e.sectionMap_at_one h n v).symm)⟩

include m in
/-- One may instead fix the identity block on the source. -/
theorem exists_targetBlock : ∃ y c, P.BlockEmbedding D 1 y c := by
  obtain ⟨x,l⟩ := exists_liesOver m 1
  have t := l.translate x⁻¹
  rw [inv_mul_cancel,mul_one] at t
  exact ⟨_,t.exists_embedding⟩

variable (P D) (h n)

/-- Proposition II.11, with the complete criterion for algebra maps over any field. -/
theorem hom_iff_blockEmbedding : Nonempty (P.algebra h n ⟶ D.algebra h n) ↔
    ∃ x c, P.BlockEmbedding D x 1 c := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨x,l⟩ := exists_liesOver f 1
    exact ⟨x,l.exists_embedding⟩
  · rintro ⟨x,c,e⟩
    exact ⟨e.hom h n⟩

omit [Fintype G] in
include n in
/-- An inclusion after choosing the same frame and matching bases.
The hypotheses on coefficients are only imposed where they are defined. -/
theorem embedding_of_restriction (sub : D.H ≤ P.H) (le : P.F ≤ D.F)
    (prod : ∀ a b, a ∈ P.F → b ∈ P.F → P.mulCoeff a b = D.mulCoeff a b)
    (act : ∀ t a, t ∈ D.H → a ∈ P.F → P.transportCoeff t a = D.transportCoeff t a) :
    P.BlockEmbedding D 1 1 (fun _ => 1) := by
  refine ⟨by simpa only [stabilizerAt_one] using sub,by simpa only [supportAt_one] using le,?_,?_⟩
  · intro a b ha hb
    simp only [mul_one,one_mul,blockProduct_at_one _ n]
    exact prod a b ((P.active_identity _).mp ha) ((P.active_identity _).mp hb)
  · intro a t ha ht
    rw [D.stabilizerAt_one] at ht
    simp only [one_mul,mul_one,blockAction_identity _ n]
    exact act t a ht ((P.active_identity _).mp ha)

end CatLib.TwistedEtaleDatum
