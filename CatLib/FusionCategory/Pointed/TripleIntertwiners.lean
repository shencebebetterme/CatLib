/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:10:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitFamilies
public import CatLib.Models.GradedVec.Twist.DoubleSubcategory

/-! # Transversality on subgroup triples by averaging a coset functional -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Fintype G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    (X : Center (TwistedGradedVec ω h))
local notation "R" => Bimod.regular P.alg
local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

variable (T : DoubleTriple ω)

/-- In right conjugation coordinates the alternating character is ψ(a,x)/ψ(x,a). -/
def Separates : Prop :=
  ∀ a : P.H, a.val ∈ T.K → (∀ x : P.H, x.val ∈ T.H →
    T.B a.val x.val = P.ψ a x / P.ψ x a) → a = 1

def Transverse : Prop :=
  ∀ Y : Center (TwistedGradedVec ω h), T.objects h Y →
    ∀ f : Maps Y (R), (∀ x, act Y (R) x f = f) → UnitLike P Y f

include n in
theorem transverse_of_separates (cover : T.H ⊔ P.H = ⊤) (sep : Separates P T) :
    Transverse P T := by
  intro Y hY f fixed
  have eq (a : G) (x : P.H) (p : a*x.val=x.val*a) (v : Y.1.obj.obj ⟨a⟩) :
      transport (R) x p (f a v) = f a (centralTransport Y x.val p v) := by
    simpa only [fixed] using act_apply Y (R) f x p v
  constructor
  · intro a ha v
    by_contra hv
    obtain ⟨ka,acts⟩ := hY a ⟨v,0,fun e => hv (by rw [e,map_zero])⟩
    have ah : a ∈ P.H := by
      by_contra ne
      exact hv (SubgroupAlgebra.off_zero P.H (Set.toFinite _) ne _)
    apply ha
    refine congrArg Subtype.val (sep ⟨a,ah⟩ ka fun x hx => ?_)
    let p := T.commute ka hx
    have e := (regular_scalar P ⟨a,ah⟩ x p (f a v)).symm.trans (eq a x p v)
    rw [acts _ hx,map_smul] at e
    exact Units.ext (smul_left_injective k hv e.symm)
  · intro z p v
    let := T.normalH
    have hz : z ∈ (↑(T.H ⊔ P.H) : Set G) := by simp [cover]
    rw [Subgroup.normal_mul] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have q : 1*x=x*1 := by simp
    have r : 1*y=y*1 := by simp
    have e := centralTransport_comp Y x y q r v p
    simp [doubleTheta,n.left,rightConjugation,n.middle,n.right] at e
    change f 1 (centralTransport Y (x*y) p v) = _
    rw [← e,← eq 1 ⟨y,hy⟩ r,regular_one n]
    by_cases hv : v = 0
    · rw [hv,map_zero]
    obtain ⟨_,acts⟩ := hY 1 ⟨v,0,hv⟩
    have one : T.B 1 x = 1 := inv_eq_one.mp (T.swap.B_one n hx)
    rw [acts x hx,one,Units.val_one,one_smul]


local notation "Y" => T.regularObject h n

/-- Evaluate the regular fibre at the identity and project to one subgroup degree. -/
def atDegree (a : P.H) : Maps (Y) (R) :=
  Pi.single a.val
    (show T.regularFiber a.val →ₗ[k] fiber (R) a.val from
      { toFun := fun v => v.val 1 • P.basis a
        map_add' := fun v w => add_smul (v.val 1) (w.val 1) _
        map_smul' := fun c v => mul_smul c (v.val 1) _ })

theorem atDegree_self (a : P.H) (v : T.regularFiber a.val) :
    atDegree n P T a a.val v = v.val 1 • P.basis a := by
  unfold atDegree
  rw [Pi.single_eq_same]
  rfl

theorem atDegree_shift (a x : P.H) (v : T.regularFiber a.val)
    (zero : v.val x.val = 0) :
    act (Y) (R) x (atDegree n P T a) a.val v = 0 := by
  let b := rightConjugation x.val a.val
  let p : a.val*x.val=x.val*b := ConjugationAction.target_eq _ _
  apply (transport (R) x p).injective
  rw [act_apply,map_zero,T.regular_transport h n]
  by_cases e : b = a.val
  · have u : ∀ (c : G) (r : a.val*x.val=x.val*c), c = a.val →
        atDegree n P T a c (T.regularMap h x.val r v) = 0 := by
      rintro _ r rfl
      rw [atDegree_self]
      change (((doubleTheta ω a.val x.val 1 : kˣ) : k) * v.val (x.val*1)) • _ = _
      rw [mul_one,zero,mul_zero,zero_smul]
    exact u b p e
  · simp only [atDegree,Pi.single_eq_of_ne e,LinearMap.zero_apply]

def orbitSum (a : P.H) : Maps (Y) (R) := ∑ x, act (Y) (R) x (atDegree n P T a)

theorem orbitSum_fixed (a x : P.H) :
    act (Y) (R) x (orbitSum n P T a) = orbitSum n P T a := by
  simp only [orbitSum,map_sum,act_mul]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => act (Y) (R) y (atDegree n P T a))

theorem orbitSum_value (a : P.H) (ha : a.val ∈ T.K)
    (agree : ∀ x : P.H, x.val ∈ T.H → T.B a.val x.val = P.ψ a x / P.ψ x a) :
    orbitSum n P T a a.val (T.cosetVector ha) =
      (Finset.univ.filter (fun x : P.H => x.val ∈ T.H)).card • P.basis a := by
  simp only [orbitSum,Finset.sum_apply,LinearMap.sum_apply]
  rw [← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    let p := T.commute ha hx
    apply (transport (R) x p).injective
    rw [act_apply, T.regular_actsBy h n ha hx, map_smul, atDegree_self,
      T.cosetVector_one n ha,one_smul, agree x hx, regular_scalar]
  · rename_i hx
    exact atDegree_shift n P T a x _ (by simp [DoubleTriple.cosetVector,hx])

variable [CharZero k]

theorem orbitSum_ne (a : P.H) (ha : a.val ∈ T.K)
    (agree : ∀ x : P.H, x.val ∈ T.H → T.B a.val x.val = P.ψ a x / P.ψ x a) :
    orbitSum n P T a a.val (T.cosetVector ha) ≠ 0 := by
  rw [orbitSum_value n P T a ha agree,← Nat.cast_smul_eq_nsmul k]
  apply smul_ne_zero
  · apply Nat.cast_ne_zero.mpr
    exact (Finset.card_pos.mpr ⟨(1 : P.H),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,T.H.one_mem⟩⟩).ne'
  · intro e
    exact one_ne_zero (congrFun e ⟨a.property⟩ : (1 : k) = 0)

include n in
theorem transverse_iff :
    Transverse P T ↔ T.H ⊔ P.H = ⊤ ∧ Separates P T := by
  refine ⟨fun tr => ?_,fun ⟨c,s⟩ => transverse_of_separates n P T c s⟩
  have u (a : P.H) := tr (Y) (T.regular_mem h n) _ (orbitSum_fixed n P T a)
  refine ⟨?_,fun a ha agree => ?_⟩
  · apply top_unique
    intro g _
    by_contra hg
    have e := (u 1).2 g (by simp) (T.cosetVector T.K.one_mem)
    have one (x : P.H) (hx : x.val ∈ T.H) :
        T.B (1 : P.H).val x.val = P.ψ 1 x / P.ψ x 1 := by
      have eq : P.ψ 1 x = P.ψ x 1 := by
        apply mul_left_cancel (a := (P.ψ 1 1)⁻¹)
        rw [P.law.left_unit,P.law.right_unit,n.left,n.middle,inv_one]
      rw [eq,div_self']
      exact inv_eq_one.mp (T.swap.B_one n hx)
    apply orbitSum_ne n P T 1 T.K.one_mem one
    refine e.symm.trans ?_
    rw [T.regular_transport h n]
    simp only [orbitSum,Finset.sum_apply,LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x _ => atDegree_shift n P T 1 x _ ?_
    have out : g*x.val ∉ T.H := fun hx => hg
      (((T.H ⊔ P.H).mul_mem_cancel_right ((show P.H ≤ T.H ⊔ P.H from le_sup_right) x.property)).mp
        ((show T.H ≤ T.H ⊔ P.H from le_sup_left) hx))
    change ((doubleTheta ω 1 g x.val : kˣ) : k) * (T.cosetVector T.K.one_mem).val (g*x.val) = 0
    simp [DoubleTriple.cosetVector,out]
  · by_contra ne
    exact orbitSum_ne n P T a ha agree ((u a).1 a.val (fun e => ne (Subtype.ext e)) _)

end CatLib.GroupIndicator.SubgroupMaps
