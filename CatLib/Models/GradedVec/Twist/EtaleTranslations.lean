/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:25:18 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleAlgebra

/-! # Algebra endomorphisms of the regular function algebra

For H = ⊥ the section algebra is concentrated in degree one. Its
endomorphisms in the center act by right translation on functions on G.
The value at the identity is determined by one primitive idempotent.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (bot : P.H = ⊥)

/-- With trivial stabilizer every function is an identity-degree section. -/
def regularFunctions : P.transferFiber 1 ≃ₗ[k] (G → k) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f,fun _ ne => (ne (by simp [active])).elim,by
    intro x t ht
    rw [P.transition_unit n x ht,Units.val_one,one_mul]
    rw [bot,Subgroup.mem_bot] at ht
    rw [ht,mul_one]⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype G]
local notation "T" => P.algebra h n
local notation "Vₚ" => P.diagram

/-- The degree-one component of an algebra endomorphism. -/
def endUnitFiber (s : End (T)) : P.transferFiber 1 →ₗ[k] P.transferFiber 1 :=
  (s.asHom.hom.f.hom.app ⟨1⟩).hom

theorem endUnitFiber_unit (s : End (T)) :
    P.endUnitFiber h n s (P.unitSection n) = P.unitSection n := by
  have eq := congrArg (fun m : 𝟙_ _ ⟶ (T).X =>
    m.f.hom.app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1))) (IsMonHom.one_hom s.asHom.hom)
  change P.endUnitFiber h n s ((P.unitMap n).app ⟨1⟩ (unitVector rfl)) =
    (P.unitMap n).app ⟨1⟩ (unitVector rfl) at eq
  rwa [P.unitMap_one] at eq

theorem endUnitFiber_mul (s : End (T)) (v w : P.transferFiber 1) :
    P.endUnitFiber h n s (P.sectionProduct h (one_mul 1) v w) =
      P.sectionProduct h (one_mul 1) (P.endUnitFiber h n s v) (P.endUnitFiber h n s w) := by
  let l := s.asHom.hom.f.hom
  let z := pureTensor Vₚ Vₚ (one_mul 1) v w
  have eq := congrArg (fun m : (T).X ⊗ (T).X ⟶ (T).X => m.f.hom.app ⟨1⟩ z)
    (IsMonHom.mul_hom s.asHom.hom)
  change l.app _ ((P.multiplication h).app _ z) =
    (P.multiplication h).app _ ((l ⊗ₘ l).app _ z) at eq
  dsimp only [z] at eq
  erw [tensorHom_pureTensor,P.multiplication_apply,P.multiplication_apply] at eq
  exact eq

include bot in
/-- Evaluation at 1 after a central algebra endomorphism is evaluation at t. -/
theorem exists_evaluation (s : End (T)) :
    ∃ t, ∀ v : P.transferFiber 1, (P.endUnitFiber h n s v).val 1 = v.val t := by
  let E := P.regularFunctions n bot
  let l := P.endUnitFiber h n s
  let φ := (LinearMap.proj (1 : G)).comp (E.toLinearMap.comp l)
  let d (t : G) := E.symm (Pi.single t ((P.unitSection n).val t))
  have nz : ∃ t, φ (d t) ≠ 0 := by
    by_contra! vanish
    have sum : ∑ t, d t = P.unitSection n := by
      dsimp only [d]
      rw [← map_sum,Finset.univ_sum_single]
      rfl
    have z : φ (P.unitSection n) = 0 := by rw [← sum,map_sum]; simp [vanish]
    change (P.endUnitFiber h n s (P.unitSection n)).val 1 = 0 at z
    rw [P.endUnitFiber_unit] at z
    exact (P.γ 1 1)⁻¹.ne_zero z
  obtain ⟨t,ht⟩ := nz
  refine ⟨t,fun v => ?_⟩
  have e : P.sectionProduct h (one_mul 1) (d t) v =
      ((P.γ 1 1 : k) * v.val t) • d t := by
    apply Subtype.ext
    funext x
    change (P.blockProduct 1 1 x : k) * (Pi.single t ((P.unitSection n).val t) : G → k) x *
      v.val x = (P.γ 1 1 : k) * v.val t * (Pi.single t ((P.unitSection n).val t) : G → k) x
    rw [P.blockProduct_one_left n (by simp [active])]
    by_cases eq : x = t
    · rw [eq,mul_right_comm]
    · simp [Pi.single_eq_of_ne eq]
  have prod := P.endUnitFiber_mul h n s (d t) v
  rw [e,map_smul] at prod
  have w := congrArg (fun z : P.transferFiber 1 => z.val 1) prod.symm
  change (P.blockProduct 1 1 1 : k) * φ (d t) * (l v).val 1 =
    (P.γ 1 1 : k) * v.val t * φ (d t) at w
  rw [P.blockProduct_one_left n (by simp [active]),mul_right_comm] at w
  exact mul_left_cancel₀ (P.γ 1 1).ne_zero (mul_right_cancel₀ ht w)

include bot

/-- Centrality propagates evaluation at t to the translation f(x) ↦ f(xt). -/
theorem exists_translation (s : End (T)) :
    ∃ t, ∀ (v : P.transferFiber 1) (x : G), (P.endUnitFiber h n s v).val x = v.val (x*t) := by
  obtain ⟨t,eval⟩ := P.exists_evaluation h n bot s
  refine ⟨t,fun v x => ?_⟩
  have p : 1*x=x*1 := by simp
  let l := P.endUnitFiber h n s
  have eq : l (P.translate h x p v) = P.translate h x p (l v) :=
    (congrArg l (P.centerObject_transport h n x p v).symm).trans
      ((map_centralTransport s.asHom.hom x p v).trans (P.centerObject_transport h n x p (l v)))
  have w := congrArg (fun z : P.transferFiber 1 => z.val 1) eq.symm
  change (doubleTheta ω 1 x 1 : kˣ).val * (P.endUnitFiber h n s v).val (x*1) =
    (P.endUnitFiber h n s (P.translate h x p v)).val 1 at w
  rw [eval] at w
  change _ = (doubleTheta ω 1 x t : kˣ).val * v.val (x*t) at w
  simpa [doubleTheta,n.left,n.right,n.middle] using w

omit [Fintype G] in
include n in
private theorem eval_injective {x y : G} (e : ∀ v : P.transferFiber 1, v.val x = v.val y) :
    x = y := by
  by_contra ne
  have eq := e ((P.regularFunctions n bot).symm (Pi.single x 1))
  change (Pi.single x 1 : G → k) x = (Pi.single x 1 : G → k) y at eq
  simp [Pi.single_eq_of_ne (Ne.symm ne)] at eq

/-- The point t with f ↦ (x ↦ f(xt)) is multiplicative under composition. -/
def translationPoint : End (T) →* G where
  toFun s := (P.exists_translation h n bot s).choose
  map_one' := by
    apply P.eval_injective n bot
    intro v
    have e := (P.exists_translation h n bot 1).choose_spec v 1
    rw [one_mul] at e
    exact e.symm
  map_mul' s r := by
    apply P.eval_injective n bot
    intro v
    have eq := (P.exists_translation h n bot (s*r)).choose_spec v 1
    change (P.endUnitFiber h n s (P.endUnitFiber h n r v)).val 1 = _ at eq
    rw [(P.exists_translation h n bot s).choose_spec,
      (P.exists_translation h n bot r).choose_spec,one_mul,one_mul] at eq
    exact eq.symm

/-- Evaluation detects the entire algebra endomorphism because all other
homogeneous components vanish. -/
theorem translationPoint_injective : Function.Injective (P.translationPoint h n bot) := by
  intro s r eq
  apply End.ext
  apply Mon.Hom.ext
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  funext x
  by_cases ha : a = 1
  · subst a
    change (P.endUnitFiber h n s v).val x = (P.endUnitFiber h n r v).val x
    exact ((P.exists_translation h n bot s).choose_spec v x).trans
      ((congrArg (fun t => (show P.transferFiber 1 from v).val (x*t)) eq).trans
        ((P.exists_translation h n bot r).choose_spec v x).symm)
  · have zero (w : P.transferFiber a) : w.val x = 0 := by
      apply w.property.1
      intro act
      have mem := P.le act
      rw [bot,Subgroup.mem_bot] at mem
      exact ha ((rightConjugation x).injective (mem.trans (map_one _).symm))
    exact (zero _).trans (zero _).symm

end CatLib.TwistedEtaleDatum
