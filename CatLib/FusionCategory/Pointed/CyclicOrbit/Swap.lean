/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:36:23 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Tests

/-! # Squaring a swap of the electric and cyclic Lagrangians -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G
open FusionCenter DoubleTriple Limits BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable [Fintype G] [IsAlgClosed k] [CharZero k]
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))
local notation "N" => trivial_normalized (𝕜 := k) G

open scoped IsMulCommutative

theorem canonical_flux {X : Center (Untwisted k G)} (x : (S₀).property X)
    (a : G) (ha : HasFlux X a) : a = 1 := by
  rw [canonical_diagonal,subcategory_property _ (N)] at x
  exact Subgroup.mem_bot.mp (x a ha).choose

omit [IsAlgClosed k] [CharZero k] in
theorem square_flux (F : LinearBraidedEquivalence k (Z) (Z)) (p : MulAut G)
    (j : scalarCocycles G kˣ) (eq : (of F)^2 = inductionClass p j) (Y : Z) (c : G)
    (h : HasFlux (F.equiv.functor.obj (F.equiv.functor.obj Y)) c) : HasFlux Y (p c) := by
  let E := linearMapEquivalence (k := k) (scalarAuto p j)
  rw [sq,of_mul] at eq
  obtain ⟨e,_⟩ := of_eq_iff.mp (show of (F.trans F) = of E from eq)
  let W := (F.trans F).equiv.functor.obj Y
  let : Nontrivial ((eval k c).obj ((Center.forget (V)).obj W)) := h
  let r := (eval k c).mapIso ((Center.forget (V)).mapIso (e.app Y))
  exact r.toLinearEquiv.injective.nontrivial

variable (R : Subgroup G) [R.Normal] [IsCyclic R]
local notation "L" => DoubleTriple.subcategory (trivialTwist k G) (diagonal kˣ R)

/-- The square of a swap takes each generator to a conjugate. For the
first crossing use the regular representation to detect a primitive
weight. For the second, use the very representation obtained by the swap. -/
theorem swap_conjugate (F : LinearBraidedEquivalence k (Z) (Z))
    (s : of F • S₀ = L) (r : of F • (show Sub from L) = S₀)
    (b : G) (gen : Subgroup.zpowers b = R)
    (p : MulAut G) (j : scalarCocycles G kˣ) (eq : (of F)^2 = inductionClass p j) :
    IsConj b (p b) := by
  have hb : b ∈ R := gen ▸ Subgroup.mem_zpowers b
  obtain ⟨Y,sy,y,f⟩ := diagonal_test k R b hb
  let X := F.equiv.functor.obj Y
  let : Simple X := simple_obj F.equiv.functor Y
  have x : (S₀).property X := ((smul_eq_iff F _ _).mp r Y).mp y
  have flux (U : Center (Untwisted k G)) (z : (S₀).property U) (a : G)
      (ha : HasFlux (F.equiv.functor.obj U) a) : a ∈ R := by
    have w := ((smul_eq_iff F _ _).mp s U).mp z
    rw [subcategory_property _ (N)] at w
    exact (w a ha).choose
  have ord : orderOf b = Nat.card R := by rw [← Nat.card_zpowers,gen]
  let : NeZero (Nat.card R) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (Nat.card R)
  obtain ⟨W,w,d⟩ := regular_weight b t (by rw [ord]; exact ht.pow_eq_one)
  have e : LinkEigen t X (F.equiv.functor.obj W) := ((d.link f).map F.equiv.functor).swap
  obtain ⟨a,fa,wa⟩ := weight_of_link e (canonical_flux x)
  obtain ⟨u,hu,wb⟩ := wa.at_generator (flux W w a fa) ht gen
  have d' : LinkEigen u X (F.equiv.functor.obj X) := ((wb.link f).map F.equiv.functor).swap
  obtain ⟨c,fc,wc⟩ := weight_of_link d' (canonical_flux x)
  have h : IsConj c b := wb.conjugate wc hb (flux X x c fc) hu
  have g : IsConj b (p c) := f.conjugate (square_flux F p j eq Y c fc)
  apply g.trans
  obtain ⟨l,hl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨p l,by rw [← hl,map_mul,map_mul,map_inv]⟩

theorem swap_involution (van : Subsingleton (ScalarH2 G kˣ))
    (b : G) (gen : Subgroup.zpowers b = R)
    (detect : ∀ p : MulAut G, IsConj b (p b) → ∃ x : G, p = MulAut.conj x)
    (a : A) (s : a • S₀ = L) (r : a • (show Sub from L) = S₀) :
    a^2 = 1 := by
  obtain ⟨F,rfl⟩ := Quotient.exists_rep a
  change (of F)^2 = 1
  change of F • S₀ = L at s
  change of F • (show Sub from L) = S₀ at r
  have stab : (of F)^2 • S₀ = S₀ := by rw [sq,mul_smul,s,r]
  obtain ⟨p,j,e⟩ := (mem_stabilizer_iff_parameters _).mp stab
  rw [e,inductionClass_eq_one_iff]
  exact ⟨detect p (swap_conjugate R F s r b gen p j e),van.allEq _ _⟩

end CatLib.TwistedGradedVec