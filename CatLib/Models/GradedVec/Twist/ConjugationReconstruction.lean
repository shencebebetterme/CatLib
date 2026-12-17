/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:06:54 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ConjugationAction
public import CatLib.Models.GradedVec.LineTensorFiber

/-! # Recovering homogeneous transport from a half-braiding

For a central graded space (V,β), the restriction of β to k_x identifies
V_a with V_{x⁻¹ax}. Naturality on the maps k_x → W determines β on every
homogeneous tensor in V ⊗ W.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (Z : Center (TwistedGradedVec ω h))
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "L" => GradedVec.line k
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst Z)

/-- The restriction β_{k_x} on degree ax = xb yields r_x : V_a ≃ V_b. -/
def centralTransport {a b : G} (x : G) (p : a*x=x*b) : (V).obj ⟨a⟩ ≃ₗ[k] (V).obj ⟨b⟩ :=
  (lineRightFiber V (rfl : a*x=a*x)).trans
    ((((GradedVec.eval k (a*x)).mapIso (Z.2.β (L x))).toLinearEquiv).trans (lineLeftFiber V p.symm).symm)

/-- The action on flux spaces is characterized by crossing the canonical basis vector of k_x. -/
theorem centralTransport_line {a b : G} (x : G) (p : a*x=x*b) (v : (V).obj ⟨a⟩) :
    (Z.2.β (L x)).hom.hom.app ⟨a*x⟩ (pureTensor V (L x).obj rfl v (lineVector x)) =
    pureTensor (L x).obj V p.symm (lineVector x) (centralTransport Z x p v) := by
  exact ((lineLeftFiber V p.symm).apply_symm_apply _).symm

/-- Evaluation on homogeneous lines computes the original half-braiding on arbitrary
W by β_W(v_a ⊗ w_x) = w_x ⊗ r_x(v_a). -/
theorem centralTransport_pure (W : TwistedGradedVec ω h) {a x b g : G}
    (p : a*x=x*b) (s : a*x=g) (v : (V).obj ⟨a⟩) (w : W.obj.obj ⟨x⟩) :
    (Z.2.β W).hom.hom.app ⟨g⟩ (pureTensor V W.obj s v w) =
    pureTensor W.obj V (p.symm.trans s) w (centralTransport Z x p v) := by
  subst g
  let f : (show TwistedGradedVec ω h from L x) ⟶ W := fromLine w
  have eq := congrArg (fun t : Z.1 ⊗ (show TwistedGradedVec ω h from L x) ⟶ W ⊗ Z.1 =>
    t.hom.app ⟨a*x⟩ (pureTensor V (L x).obj rfl v (lineVector x))) (Z.2.naturality f)
  change (Z.2.β W).hom.hom.app _ ((V ◁ f.hom).app _ _) =
    (f.hom ▷ V).app _ ((Z.2.β (L x)).hom.hom.app _ _) at eq
  have fw : f.hom.app ⟨x⟩ (lineVector x) = w := fromLine_vector w
  simpa only [whiskerLeft_pureTensor, centralTransport_line Z x p, whiskerRight_pureTensor,fw] using eq

open ConjugationAction in
/-- The hexagon recovers the DPR multiplier in r_y(r_x(v)) = θ_a(x,y)r_{xy}(v). -/
theorem centralTransport_comp {a b c : G} (x y : G) (p : a*x=x*b) (q : b*y=y*c)
    (v : (V).obj ⟨a⟩) (t : a*(x*y)=(x*y)*c) :
    centralTransport Z y q (centralTransport Z x p v) =
      ((doubleTheta ω a x y : kˣ) : k) • centralTransport Z (x*y) t v := by
  let X : TwistedGradedVec ω h := L x
  let Y : TwistedGradedVec ω h := L y
  have hex : (α_ Z.1 X Y).hom ≫ (Z.2.β (X ⊗ Y)).hom ≫ (α_ X Y Z.1).hom =
      ((Z.2.β X).hom ▷ Y) ≫ (α_ X Z.1 Y).hom ≫ (X ◁ (Z.2.β Y).hom) := by
    rw [Z.2.monoidal]
    simp
  let w := lineVector (k := k) x
  let z := lineVector (k := k) y
  let Bx : V ⊗ X.obj ⟶ X.obj ⊗ V := (Z.2.β X).hom.hom
  let By : V ⊗ Y.obj ⟶ Y.obj ⊗ V := (Z.2.β Y).hom.hom
  let Bxy : V ⊗ (X.obj ⊗ Y.obj) ⟶ (X.obj ⊗ Y.obj) ⊗ V := (Z.2.β (X ⊗ Y)).hom.hom
  have bx : Bx.app ⟨a*x⟩ (pureTensor V X.obj rfl v w) =
      pureTensor X.obj V p.symm w (centralTransport Z x p v) := centralTransport_line Z x p v
  have by' : By.app ⟨b*y⟩ (pureTensor V Y.obj rfl (centralTransport Z x p v) z) =
      pureTensor Y.obj V q.symm z (centralTransport Z y q (centralTransport Z x p v)) :=
    centralTransport_line Z y q _
  have bxy (s : a*(x*y)=a*x*y) : Bxy.app ⟨a*x*y⟩ (pureTensor V (X.obj ⊗ Y.obj) s v
      (pureTensor X.obj Y.obj rfl w z)) = pureTensor (X.obj ⊗ Y.obj) V (t.symm.trans s)
        (pureTensor X.obj Y.obj rfl w z) (centralTransport Z (x*y) t v) :=
    centralTransport_pure Z (X ⊗ Y) t s v _
  let v₃ := pureTensor (V ⊗ X.obj) Y.obj rfl (pureTensor V X.obj rfl v w) z
  have eq := congrArg (fun f => f.hom.app ⟨a*x*y⟩ v₃) hex
  change ((twistAssociator ω X.obj Y.obj V).hom.app _ (Bxy.app _
      ((twistAssociator ω V X.obj Y.obj).hom.app _ v₃))) =
    (X.obj ◁ By).app _ ((twistAssociator ω X.obj V Y.obj).hom.app _
      ((Bx ▷ Y.obj).app _ v₃)) at eq
  simp only [v₃, twistAssociator_hom_pureTensor, map_smul, bx, by', bxy,
    whiskerRight_pureTensor, whiskerLeft_pureTensor] at eq
  have sg : x*(y*c) = a*x*y := by rw [← q,← mul_assoc,← p]
  let i := (lineLeftFiber V (rfl : y*c=y*c)).trans
    (lineLeftFiber ((L y).obj ⊗ V) sg)
  have shift (u : (V).obj ⟨c⟩) :
      pureTensor X.obj (Y.obj ⊗ V) (by rw [←mul_assoc,←p]) w (pureTensor Y.obj V q.symm z u) = i u :=
    ConjugationAction.flatten_degree ..
  have insert (u : (V).obj ⟨c⟩) :
      pureTensor X.obj (Y.obj ⊗ V) sg w (pureTensor Y.obj V rfl z u) = i u := rfl
  have ei : (ω a x y : k) • (ω x y c : k) • i (centralTransport Z (x*y) t v) =
      (ω x b y : k) • i (centralTransport Z y q (centralTransport Z x p v)) := by
    simpa only [shift, insert] using eq
  have scalar : ω a x y * ω x y c = ω x b y * doubleTheta ω a x y := by
    have eb : rightConjugation x a = b := mul_left_cancel ((target_eq a x).symm.trans p)
    have ec : rightConjugation (x*y) a = c := mul_left_cancel ((target_eq a (x*y)).symm.trans t)
    rw [doubleTheta,eb,ec,mul_comm (ω x b y), div_mul_cancel]
  rw [smul_smul, ← Units.val_mul, scalar,Units.val_mul, mul_smul] at ei
  apply i.injective
  rw [map_smul]
  exact (smul_right_injective _ (ω x b y).ne_zero) ei.symm

/-- A half-braiding gives a projective conjugation action on its underlying graded space. -/
def conjugationAction : GradedVec.ConjugationAction ω V where
  transport := centralTransport Z
  comp x y p q v := centralTransport_comp Z x y p q v _

/-- Reconstructing the crossings from their restriction to the lines recovers β itself. -/
theorem conjugationAction_crossing (W : TwistedGradedVec ω h) :
    (conjugationAction Z).crossing W.obj = (Z.2.β W).hom.hom := by
  apply homogeneousTensor_ext
  intro a x v w
  let p := ConjugationAction.target_eq a x
  rw [ConjugationAction.crossing_pure _ _ p, centralTransport_pure Z W p]
  rfl

variable {X : TwistedGradedVec ω h}

/-- Crossing a line in the central object of r recovers the original r_x on every fibre. -/
theorem centralTransport_centerObject (r : ConjugationAction ω X.obj) {a b : G}
    (x : G) (p : a*x=x*b) (v : X.obj.obj ⟨a⟩) :
    centralTransport (ConjugationAction.centerObject h r) x p v = r.transport x p v := by
  apply (lineLeftFiber X.obj p.symm).injective
  exact (centralTransport_line (ConjugationAction.centerObject h r) x p v).symm.trans
    (r.crossing_pure _ p rfl v _)

private theorem halfBraiding_ext {C : Type*} [Category C] [MonoidalCategory C] {A : C}
    {s t : HalfBraiding A} (e : ∀ W, (s.β W).hom = (t.β W).hom) : s = t := by
  have eq : s.β = t.β := funext fun W => Iso.ext (e W)
  cases s
  cases t
  cases eq
  rfl

private theorem action_ext {U : Discrete G ⥤ ModuleCat.{u} k} {r s : ConjugationAction ω U}
    (e : ∀ {a b : G} (x : G) (p : a*x=x*b) (v : U.obj ⟨a⟩), r.transport x p v = s.transport x p v) :
    r = s := by
  have eq : @r.transport = @s.transport := by
    funext a b x p
    exact LinearEquiv.ext (e x p)
  cases r
  cases s
  cases eq
  rfl

/-- On a fixed finite graded space V, half-braidings are in bijection with
θ-projective conjugation actions, for any grading group G. -/
def halfBraidingEquivAction (X : TwistedGradedVec ω h) :
    HalfBraiding X ≃ ConjugationAction ω X.obj where
  toFun β := conjugationAction ⟨X, β⟩
  invFun r := (ConjugationAction.centerObject h r).2
  left_inv β := by
    exact halfBraiding_ext fun W =>
      ObjectProperty.hom_ext _ (conjugationAction_crossing ⟨X, β⟩ W)
  right_inv r := by exact action_ext fun x p v => centralTransport_centerObject r x p v

variable {Z} {T : Center (TwistedGradedVec ω h)}

/-- A central morphism preserves transport between conjugate fibres. -/
theorem map_centralTransport (f : Z ⟶ T) {a b : G} (x : G) (p : a*x=x*b) (v : (V).obj ⟨a⟩) :
    f.f.hom.app ⟨b⟩ (centralTransport Z x p v) =
      centralTransport T x p (f.f.hom.app ⟨a⟩ v) := by
  apply (lineLeftFiber T.1.obj p.symm).injective
  let W : TwistedGradedVec ω h := L x
  have eq := congrArg (fun t : Z.1 ⊗ W ⟶ W ⊗ T.1 =>
    t.hom.app ⟨a*x⟩ (pureTensor V W.obj rfl v (lineVector x))) (f.comm W)
  change (T.2.β W).hom.hom.app _ ((f.f.hom ▷ W.obj).app _ _) =
    (W.obj ◁ f.f.hom).app _ ((Z.2.β W).hom.hom.app _ _) at eq
  let F : V ⟶ T.1.obj := f.f.hom
  have eqZ := centralTransport_pure Z W p rfl v (lineVector x)
  have eqT := centralTransport_pure T W p rfl (F.app ⟨a⟩ v) (lineVector x)
  change (T.2.β W).hom.hom.app _ ((F ▷ W.obj).app _ _) =
    (W.obj ◁ F).app _ ((Z.2.β W).hom.hom.app _ _) at eq
  simpa only [lineLeftFiber_apply, whiskerRight_pureTensor, eqZ, eqT,
    whiskerLeft_pureTensor] using eq.symm

/-- A graded map commuting with all r_x intertwines the entire half-braiding. -/
def homOfTransport (f : Z.1 ⟶ T.1) (comm : ∀ {a b : G} (x : G) (p : a*x=x*b) (v : (V).obj ⟨a⟩),
    f.hom.app ⟨b⟩ (centralTransport Z x p v) = centralTransport T x p (f.hom.app ⟨a⟩ v)) :
    Z ⟶ T where
  f := f
  comm W := by
    apply ObjectProperty.hom_ext (IsFinite k G)
    let F : V ⟶ T.1.obj := f.hom
    change (F ▷ W.obj) ≫ (T.2.β W).hom.hom = (Z.2.β W).hom.hom ≫ (W.obj ◁ F)
    apply homogeneousTensor_ext
    intro a x v w
    let p := ConjugationAction.target_eq a x
    simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
      centralTransport_pure T W p, centralTransport_pure Z W p]
    exact (congrArg (fun u => pureTensor W.obj T.1.obj p.symm w u) (comm x p v).symm).trans
      (whiskerLeft_pureTensor W.obj V p.symm F w (centralTransport Z x p v)).symm

end CatLib.TwistedGradedVec
