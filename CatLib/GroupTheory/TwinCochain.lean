/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:15:34 +08:00
-/
module

public import CatLib.GroupTheory.TwinBlocks
public import CatLib.GroupTheory.TwinCyclic

/-! # Trivializations on the stabilizer extending a marked block

A second possible Lagrangian extension in *Twin Algebras*, Corollary II.12,
has support H. Its cochain ψ must extend γ on F and satisfy
ψ(a,t)/ψ(t,t⁻¹at) = R(t,a) on F × H. These conditions force uniqueness
up to a gauge fixed on F whenever H/F is cyclic.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open scoped Classical
variable {G U : Type*} [Group G] [CommGroup U] {ω : G → G → G → U}
    (P D : TwistedEtaleDatum ω) {a b y t : G} {c : G → U}

/-- The action correction in II.5 in terms of the conjugation cochain Γ.
For right transport it is Γ_x(a,t)/Γ_x(t,t⁻¹at). -/
theorem blockAction_eq_conjugationCochain (a t x : G) :
    P.blockAction a t x = conjugationCochain ω x a t /
      conjugationCochain ω x t (rightConjugation t a) *
      P.transportCoeff (rightConjugation x t) (rightConjugation x a) := by
  have e := conjugationCochain_crossing ω a t x
  rw [blockAction,transition,← mul_div_assoc,div_mul_eq_mul_div,
    div_eq_div_iff_mul_eq_mul]
  calc
    _ = (conjugationCochain ω x t (rightConjugation t a) * doubleTheta ω a t x) *
        P.transportCoeff (rightConjugation x t) (rightConjugation x a) := by ac_rfl
    _ = _ := by rw [e]; ac_rfl

/-- Product in the rescaled basis c(a)e_a of the block at y, restricted to J. -/
def frameCochain (J : Subgroup G) (y : G) (c : G → U) (a b : J) : U :=
  c a * c b * D.blockProduct a b y / c (a*b : G)

theorem frameCochain_assoc (h : IsAssociatorCocycle ω)
    {J : Subgroup G} (le : J ≤ D.supportAt y) (c : G → U) :
    IsSubgroupAlgebraCochain ω J (D.frameCochain J y c) := by
  intro a b d
  have eq := D.blockProduct_assoc h (le a.property) (le b.property) (le d.property)
  apply Additive.ofMul.injective
  simp only [frameCochain,Subgroup.coe_mul,mul_assoc (a : G) b.val d.val,
    ofMul_mul,ofMul_div] at *
  rw [show Additive.ofMul (D.blockProduct a b y) =
    Additive.ofMul (ω a b d) + (Additive.ofMul (D.blockProduct b d y) +
    Additive.ofMul (D.blockProduct a (b*d : G) y)) -
    Additive.ofMul (D.blockProduct (a*b : G) d y) from eq_sub_of_add_eq eq]
  abel

/-- The conditions for a trivialization on H to extend the product and
conjugation action of the original F-graded block. -/
structure CompatibleExtension (ψ : P.H → P.H → U) : Prop where
  product : ∀ a b : P.H, a.val ∈ P.F → b.val ∈ P.F → ψ a b = P.mulCoeff a b
  crossing : ∀ t a b : P.H, a.val ∈ P.F → a*t = t*b → ψ a t / ψ t b = P.transportCoeff t a

variable {P D}

/-- An embedding into a block supported on H forces both compatibility
conditions after pulling back the target basis along the embedding. -/
theorem BlockEmbedding.compatibleExtension (e : P.BlockEmbedding D 1 y c)
    (n : IsNormalizedAssociator ω) (le : P.H ≤ D.supportAt y) :
    P.CompatibleExtension (D.frameCochain P.H y c) := by
  constructor
  · intro a b ha hb
    have eq := e.product ((P.active_identity a).mpr ha) ((P.active_identity b).mpr hb)
    rw [P.blockProduct_at_one n] at eq
    exact (div_eq_iff_eq_mul.mpr eq.symm)
  · intro t a b ha p
    have q : (a : G)*t.val=t.val*b.val := congrArg Subtype.val p
    have r := rightConjugation_target q
    have w := e.action ((P.active_identity a).mpr ha) (D.supportAt_le y (le t.property))
    rw [P.blockAction_identity n,r] at w
    have z := D.blockProduct_comm (le a.property) (le t.property)
    rw [r,mul_assoc] at z
    change D.blockProduct a t y = D.blockProduct t b y * D.blockAction a t y at z
    rw [frameCochain,frameCochain,z,q,div_div_div_cancel_right,
      div_eq_iff_eq_mul]
    calc
      _ = (c a * D.blockAction a t y) * (c t * D.blockProduct t b y) := by ac_rfl
      _ = _ := by rw [← w]; ac_rfl

section
variable {k : Type*} [Field k] [IsAlgClosed k] {η : G → G → G → kˣ}
    {T : TwistedEtaleDatum η} {γ ψ : T.H → T.H → kˣ}

/-- For cyclic H/F, two compatible extensions differ by a cochain trivial on F. -/
theorem CompatibleExtension.exists_gauge [IsCyclic (T.H ⧸ T.F.subgroupOf T.H)]
    (p : T.CompatibleExtension γ) (q : T.CompatibleExtension ψ)
    (hγ : IsSubgroupAlgebraCochain η T.H γ) (hψ : IsSubgroupAlgebraCochain η T.H ψ) :
    ∃ c : T.H → kˣ, (∀ a : T.H, a.val ∈ T.F → c a = 1) ∧
      ∀ a b, γ a b * c (a*b) = c a * c b * ψ a b :=
  hγ.exists_gauge_of_cyclic_quotient hψ (T.F.subgroupOf T.H)
    (fun a b ha hb => (p.product a b ha hb).trans (q.product a b ha hb).symm)
    (fun t a b ha eq => (p.crossing t a b ha eq).trans (q.crossing t a b ha eq).symm)

end
end CatLib.TwistedEtaleDatum
