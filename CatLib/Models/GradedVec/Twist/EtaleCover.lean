/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:10:08 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleAlgebra

/-! # The full-support extension of A(H,F,γ,ε)

Dropping the equivariance conditions for t ∈ H outside F gives
A(H,F,γ,ε) → A(F,F,γ,ε_γ). On the larger algebra, right translations
corrected by the transition coefficients give an H-action trivial on F.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical MonObj
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    {a b x t : G}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- The full-support model above P, with both subgroups equal to F. -/
abbrev cover : TwistedEtaleDatum ω := P.assoc.fullSupport

/-- On the common stabilizer F, both sets of transition functions coincide. -/
theorem cover_transition (ha : P.active a x) (ht : t ∈ P.F) :
    P.cover.transition a x t = P.transition a x t := by
  rw [transition,transition,P.cover.transportCoeff_of_mem ht ha,
    P.transportCoeff_of_mem (P.le ht) ha]
  exact congrArg (· / doubleTheta ω a x t) (P.transport_on_F ⟨t,ht⟩ ⟨_,ha⟩).symm

theorem cover_equivariance (f : P.cover.transferFiber a) (x : G) (ht : t ∈ P.F) :
    f.val (x*t) = (P.transition a x t : k) * f.val x := by
  rw [f.property.2 _ _ ht]
  by_cases ha : P.active a x
  · rw [P.cover_transition ha ht]
  · rw [f.property.1 _ ha,mul_zero,mul_zero]

/-- The inclusion of H-equivariant sections into F-equivariant sections. -/
def coverInclusion (a : G) : P.transferFiber a →ₗ[k] P.cover.transferFiber a where
  toFun f := ⟨f.val,f.property.1,by
    intro x t ht
    rw [f.property.2 _ _ (P.le ht)]
    by_cases ha : P.active a x
    · rw [P.cover_transition ha ht]
    · rw [f.property.1 _ ha,mul_zero,mul_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Corrected translation D_t f(x) = f(xt)/transition(a,x,t). -/
def shift (t : P.H) (a : G) : P.cover.transferFiber a →ₗ[k] P.cover.transferFiber a where
  toFun f := ⟨fun x => f.val (x*t.val) / (P.transition a x t : k),by
    intro x hx
    dsimp only
    rw [f.property.1 _ (mt (P.active_mul_iff a x t.property).mp hx),zero_div],by
    intro x u hu
    dsimp only
    by_cases ha : P.active a x
    · let v := rightConjugation t.val u
      have hv : v ∈ P.F := P.conjugate_mem hu t.property
      have e : x*u*t.val = x*t.val*v := by
        rw [mul_assoc,ConjugationAction.target_eq u t.val,← mul_assoc]
      have law := P.transition_comp h ha (P.le hu) t.property
      rw [ConjugationAction.target_eq u t.val,← P.transition_comp h ha t.property (P.le hv)] at law
      rw [P.cover_transition ha hu,e,P.cover_equivariance _ _ hv]
      rw [← mul_div_assoc,div_eq_div_iff (P.transition _ _ _).ne_zero (P.transition _ _ _).ne_zero,
        mul_right_comm _ (f.val (x*t.val)),mul_right_comm _ (f.val (x*t.val)),
        ← Units.val_mul,← Units.val_mul,
        law,mul_comm (P.transition a (x*t.val) v)]
    · have ne := mt (P.active_mul_iff a x (P.le hu)).mp ha
      rw [f.property.1 _ (mt (P.active_mul_iff a _ t.property).mp ne),
        f.property.1 _ (mt (P.active_mul_iff a _ t.property).mp ha),zero_div,zero_div,mul_zero]⟩
  map_add' f g := Subtype.ext (funext fun _ => add_div _ _ _)
  map_smul' s f := Subtype.ext (funext fun _ => mul_div_assoc _ _ _)

theorem shift_comp (t u : P.H) (f : P.cover.transferFiber a) :
    P.shift h t a (P.shift h u a f) = P.shift h (t*u) a f := by
  apply Subtype.ext
  funext x
  change f.val (x*t.val*u.val) / (P.transition a (x*t.val) u : k) / (P.transition a x t : k) =
    f.val (x*(t.val*u.val)) / (P.transition a x (t.val*u.val) : k)
  rw [mul_assoc,← div_mul_eq_div_div_swap]
  by_cases ha : P.active a x
  · rw [← P.transition_comp h ha t.property u.property,Units.val_mul]
  · rw [f.property.1 _ (mt (P.active_mul_iff a x (P.H.mul_mem t.property u.property)).mp ha),
      zero_div,zero_div]

theorem shift_on_F (t : P.H) (ht : t.val ∈ P.F) (f : P.cover.transferFiber a) :
    P.shift h t a f = f := by
  apply Subtype.ext
  funext x
  change f.val (x*t.val) / (P.transition a x t : k) = f.val x
  rw [P.cover_equivariance _ _ ht,mul_div_cancel_left₀ _ (P.transition _ _ _).ne_zero]

theorem shift_inclusion (t : P.H) (f : P.transferFiber a) :
    P.shift h t a (P.coverInclusion a f) = P.coverInclusion a f := by
  apply Subtype.ext
  funext x
  change f.val (x*t.val) / (P.transition a x t : k) = f.val x
  rw [f.property.2 _ _ t.property,mul_div_cancel_left₀ _ (P.transition _ _ _).ne_zero]

theorem shift_translate (t : P.H) (y : G) (p : a*y=y*b) (f : P.cover.transferFiber a) :
    P.shift h t b (P.cover.translate h y p f) = P.cover.translate h y p (P.shift h t a f) := by
  apply Subtype.ext
  funext x
  change (doubleTheta ω a y (x*t.val) : kˣ).val * f.val (y*(x*t.val)) /
      (P.transition b x t : k) =
    (doubleTheta ω a y x : kˣ).val * (f.val (y*x*t.val) / (P.transition a (y*x) t : k))
  rw [mul_assoc y,← mul_div_assoc,div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _),
    mul_right_comm _ (f.val _),mul_right_comm _ (f.val _),← Units.val_mul,← Units.val_mul,
    P.transition_translate h p, mul_comm (P.transition b x t.val)]

theorem shift_product (t : P.H) (f : P.cover.transferFiber a) (g : P.cover.transferFiber b) :
    P.shift h t (a*b) (P.cover.sectionProduct h rfl f g) =
      P.cover.sectionProduct h rfl (P.shift h t a f) (P.shift h t b g) := by
  apply Subtype.ext
  funext x
  change (P.blockProduct a b (x*t.val) : k) * f.val (x*t.val) * g.val (x*t.val) /
      (P.transition (a*b) x t : k) =
    (P.blockProduct a b x : k) * (f.val (x*t.val) / (P.transition a x t : k)) *
      (g.val (x*t.val) / (P.transition b x t : k))
  by_cases ha : P.active a x
  · by_cases hb : P.active b x
    · have eq := congrArg Units.val (P.transition_product h ha hb t.property)
      simp only [Units.val_mul] at eq
      field_simp
      linear_combination (f.val (x*t.val) * g.val (x*t.val)) * eq
    · simp [g.property.1 _ (mt (P.active_mul_iff b x t.property).mp hb)]
  · simp [f.property.1 _ (mt (P.active_mul_iff a x t.property).mp ha)]

theorem shift_unit (t : P.H) : P.shift h t 1 (P.cover.unitSection n) = P.cover.unitSection n := by
  apply Subtype.ext
  funext x
  change (↑(P.γ 1 1)⁻¹ : k) / (P.transition 1 x t : k) = _
  rw [P.transition_unit n x t.property,Units.val_one,div_one]
  rfl

variable [Fintype G]

/-- A fibrewise map commuting with translation and preserving products
and the unit gives an algebra morphism between the section models. -/
def algebraHom (D : TwistedEtaleDatum ω)
    (f : ∀ a, P.transferFiber a →ₗ[k] D.transferFiber a)
    (tr : ∀ {a b} (y : G) (p : a*y=y*b) v,
      f b (P.translate h y p v) = D.translate h y p (f a v))
    (unit : f 1 (P.unitSection n) = D.unitSection n)
    (mul : ∀ {a b} (v : P.transferFiber a) (w : P.transferFiber b),
      f (a*b) (P.sectionProduct h rfl v w) = D.sectionProduct h rfl (f a v) (f b w)) :
    P.algebra h n ⟶ D.algebra h n := by
  let F : P.diagram ⟶ D.diagram := Discrete.natTrans fun ⟨a⟩ => ModuleCat.ofHom (f a)
  let g : (P.algebra h n).X ⟶ (D.algebra h n).X :=
    homOfTransport (ObjectProperty.homMk F) (by
      intro a b y p v
      change f b (centralTransport (P.centerObject h n) y p v) =
        centralTransport (D.centerObject h n) y p (f a v)
      erw [P.centerObject_transport,D.centerObject_transport]
      exact tr y p v)
  refine {hom := g,isMonHom_hom := ⟨?_,?_⟩}
  · apply fromUnit_ext
    change f 1 ((P.unitMap n).app ⟨1⟩ (unitVector rfl)) = (D.unitMap n).app ⟨1⟩ (unitVector rfl)
    rw [P.unitMap_one,D.unitMap_one,unit]
  · apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    change P.multiplication h ≫ F = (F ⊗ₘ F) ≫ D.multiplication h
    apply homogeneousTensor_ext P.diagram P.diagram
    intro a b v w
    change F.app _ ((P.multiplication h).app ⟨a*b⟩ (pureTensor P.diagram P.diagram rfl v w)) =
      (D.multiplication h).app _ ((F ⊗ₘ F).app _ (pureTensor P.diagram P.diagram rfl v w))
    erw [tensorHom_pureTensor,P.multiplication_apply,D.multiplication_apply]
    exact mul v w

/-- The canonical inclusion A(H,F) → A(F,F) of commutative algebras in the center. -/
def inclusion : P.algebra h n ⟶ P.cover.algebra h n :=
  P.algebraHom h n P.cover P.coverInclusion (fun _ _ _ => rfl) rfl (fun _ _ => rfl)

local notation "B" => P.cover.algebra h n

/-- The action on A(F,F) is by algebra morphisms in the center. -/
def shifts : P.H →* End (B) where
  toFun t := .of (P.cover.algebraHom h n P.cover (P.shift h t) (P.shift_translate h t)
    (P.shift_unit h n t) (P.shift_product h t))
  map_one' := by
    apply End.ext
    apply Mon.Hom.ext
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    exact fun v => P.shift_on_F h 1 P.F.one_mem v
  map_mul' t u := by
    apply End.ext
    apply Mon.Hom.ext
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    exact fun v => (P.shift_comp h t u v).symm

/-- The group H/F acts on the full-support algebra by the corrected translations. -/
def quotientAction : (P.H ⧸ P.F.subgroupOf P.H) →* End (B) :=
  QuotientGroup.lift _ (P.shifts h n) (by
    intro t ht
    change P.shifts h n t = 1
    apply End.ext
    apply Mon.Hom.ext
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    exact fun v => P.shift_on_F h t ht v)

/-- Every element of H/F fixes the image of A(H,F) pointwise. -/
theorem inclusion_quotientAction (q : P.H ⧸ P.F.subgroupOf P.H) :
    P.inclusion h n ≫ (P.quotientAction h n q).asHom = P.inclusion h n := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective _ q
  apply Mon.Hom.ext
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  exact fun v => P.shift_inclusion h t v

local notation "Q" => P.H ⧸ P.F.subgroupOf P.H

/-- In degree one, the indicator of a coset tF ⊆ H is an ordinary section. -/
def cosetIndicator (q : Q) : P.cover.transferFiber 1 := by
  refine ⟨fun x => if q.out.val⁻¹*x ∈ P.F then 1 else 0, ?_, ?_⟩
  · intro x ne
    exact False.elim (ne (by change rightConjugation x 1 ∈ P.F; simp))
  · intro x t ht
    dsimp only
    rw [P.cover.transition_unit n x ht,Units.val_one,one_mul,← mul_assoc,
      P.F.mul_mem_cancel_right ht]

private def sample (q : Q) : ((B).X ⟶ (B).X) →ₗ[k] k where
  toFun f := ((f.f.hom.app ⟨1⟩ (P.cosetIndicator n q) : P.cover.transferFiber 1).val 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sample_action (q d : Q) :
    P.sample h n q (P.quotientAction h n d).asHom.hom = if q = d then 1 else 0 := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective _ d
  change (P.cosetIndicator n q).val (1*t.val) / (P.transition 1 1 t : k) = _
  rw [P.transition_unit n 1 t.property,Units.val_one,div_one,one_mul]
  have eq : q.out.val⁻¹*t.val ∈ P.F ↔ q = QuotientGroup.mk' (P.F.subgroupOf P.H) t := by
    change q.out⁻¹*t ∈ P.F.subgroupOf P.H ↔ q = QuotientGroup.mk t
    rw [← QuotientGroup.eq,QuotientGroup.out_eq']
  simp only [cosetIndicator,eq]

/-- Distinct translations are linearly independent in End_Z(A(F,F)).
Evaluation on the coset indicators gives a dual family. -/
theorem quotientAction_independent :
    LinearIndependent k (fun q : Q => (P.quotientAction h n q).asHom.hom) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c sum q
  have e := congrArg (P.sample h n q) sum
  simpa [map_sum,P.sample_action] using e

end CatLib.TwistedEtaleDatum
