/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:31:33 +08:00
-/
import integrations.gln.FiniteGaloisChange
import AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.AlgebraicClosureIsomorphism

/-! # The line over the closed constant field inside an arithmetic closure -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HE Polynomial LFunctionModPrime
variable {F K : Type} [Field F] [Field K] [Algebra F K]
local notation "Ω₀" => Cl (RatFunc F)

abbrev coeff (K L : Type) [Field K] [Field L] [Algebra (RatFunc K) L] (c : K) :=
  algebraMap (RatFunc K) L (RatFunc.C c)

structure Compatible (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra (RatFunc K) (Cl (RatFunc F))] : Prop where
  fix : coord K (Cl (RatFunc F)) = coord F (Cl (RatFunc F))
  base : ∀ c : F, coeff K (Cl (RatFunc F)) (algebraMap F K c) = coeff F (Cl (RatFunc F)) c

theorem closure_tower (F K : Type) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    ∃ (_ : Algebra (RatFunc K) (Cl (RatFunc F))) (_ : Algebra (RatFunc F) (RatFunc K)),
      Compatible F K ∧ IsScalarTower (RatFunc F) (RatFunc K) (Cl (RatFunc F)) := by
  let W := Cl (RatFunc F)
  let r := IsAlgClosed.lift (R := F) (S := K) (M := W)
  let := r.toRingHom.toAlgebra
  have : IsScalarTower F K W := IsScalarTower.of_algebraMap_eq fun c => (r.commutes c).symm
  have tr : Transcendental F (coord F W) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc F) W).injective).mpr RatFunc.transcendental_X
  have ht : Transcendental K (coord F W) := tr.extendScalars _
  obtain ⟨j,hc,hx⟩ := exists_ratFunc_ringHom_of_eval2_ne_zero r.toRingHom (coord F W)
    (fun P m h => ht ⟨P,m,h⟩)
  have c (a : F) : j (RatFunc.C (algebraMap F K a)) = coeff F W a :=
    (hc _).trans ((r.commutes _).trans (IsScalarTower.algebraMap_apply F (RatFunc F) W a))
  obtain ⟨i,e⟩ := exists_ratFunc_ringHom_comp_eq_algebraMap (algebraMap F K) j c hx
  let := j.toAlgebra
  let := i.toAlgebra
  exact ⟨j.toAlgebra,i.toAlgebra,⟨hx,c⟩,IsScalarTower.of_algebraMap_eq
    fun y => (RingHom.congr_fun e y).symm⟩

variable [Algebra (RatFunc K) (Cl (RatFunc F))]

def Over (g : GK (RatFunc F)) (φ : K →+* K) : Prop :=
  ∀ c : K, g (coeff K Ω₀ c) = coeff K Ω₀ (φ c)

theorem Compatible.on_field (h : Compatible F K) {g : GK (RatFunc F)}
    {φ : K →+* K} (m : Over g φ) (v : RatFunc K) :
    ∃ y : RatFunc K, g (algebraMap (RatFunc K) _ v) = algebraMap (RatFunc K) _ y := by
  have x : g (coord K Ω₀) = coord K Ω₀ := by rw [h.fix]; exact g.commutes _
  let j := algebraMap (RatFunc K) Ω₀
  have poly (P : K[X]) :
      g (j (algebraMap K[X] (RatFunc K) P)) = j (algebraMap K[X] _ (P.map φ)) := by
    induction P using Polynomial.induction_on' with
    | add f k a b => rw [Polynomial.map_add,map_add,map_add,map_add,map_add,map_add,a,b]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X]
      simp only [map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
      exact congrArg₂ (· * ·) (m c) (congrArg (· ^ i) x)
  induction v using RatFunc.induction_on with
  | f f k _ =>
    refine ⟨(algebraMap K[X] _ (f.map φ)) / algebraMap K[X] _ (k.map φ),?_⟩
    change g (j _) = j _
    rw [map_div₀,map_div₀,map_div₀,poly,poly]

theorem Compatible.agree (h : Compatible F K) {g t : GK (RatFunc F)}
    {φ : K →+* K} (m : Over g φ) (d : Over t φ) (v : RatFunc K) :
    g (algebraMap (RatFunc K) _ v) = t (algebraMap (RatFunc K) _ v) := by
  let j := algebraMap (RatFunc K) Ω₀
  have x : g (coord K Ω₀) = t (coord K Ω₀) := by
    rw [h.fix]
    exact (g.commutes _).trans (t.commutes _).symm
  exact RingHom.congr_fun (ratfunc_ext (g.toRingHom.comp j) (t.toRingHom.comp j)
    (fun c => (m c).trans (d c).symm) x) v

omit [Algebra F K] in
theorem Over.inv {g : GK (RatFunc F)} {φ : K ≃+* K} (m : Over g φ.toRingHom) :
    Over g⁻¹ φ.symm.toRingHom := by
  intro c
  change g.symm _ = _
  apply g.symm_apply_eq.mpr
  rw [m]
  simp

abbrev extension (K : Type) [Field K] [Algebra (RatFunc K) (Cl (RatFunc F))]
    (N : OpenNormalSubgroup (GK (RatFunc F))) := geometricField (RatFunc K) N

variable (N : OpenNormalSubgroup (GK (RatFunc F)))

def Compatible.action (h : Compatible F K) {g : GK (RatFunc F)}
    {φ : K ≃+* K} (m : Over g φ.toRingHom) : extension K N ≃+* extension K N where
  toFun z := ⟨g z.val,stable_field N g (h.on_field m) _ z.property⟩
  invFun z := ⟨g⁻¹ z.val,stable_field N g⁻¹ (h.on_field m.inv) _ z.property⟩
  left_inv _z := Subtype.ext (g.symm_apply_apply _)
  right_inv _z := Subtype.ext (g.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)

variable [Algebra K (extension K N)] [IsScalarTower K (RatFunc K) (extension K N)]

omit [Algebra F K] in
theorem coe_constant (c : K) :
    (algebraMap K (extension K N) c).val = coeff K Ω₀ c := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (extension K N)]
  rfl

def Compatible.aut (h : Compatible F K) {g : GK (RatFunc F)}
    {φ : K ≃+* K} (m : Over g φ.toRingHom) : ConstantPreservingAut₃ K (extension K N) where
  σ := h.action N m
  keep c := ⟨φ c,Subtype.ext (by
    change g _ = _
    rw [coe_constant,coe_constant]
    exact m c)⟩
  keep_symm c := ⟨φ.symm c,Subtype.ext (by
    change g⁻¹ _ = _
    rw [coe_constant,coe_constant]
    exact m.inv c)⟩

theorem Compatible.lift (h : Compatible F K) {g : GK (RatFunc F)}
    {φ : K ≃+* K} (m : Over g φ.toRingHom) : Lift (h.aut N m) φ.toRingHom where
  constant c := Subtype.ext (by
    change g _ = _
    rw [coe_constant,coe_constant]
    exact m c)
  fix := Subtype.ext (by
    change g (coord K Ω₀) = coord K Ω₀
    rw [h.fix]; exact g.commutes _)

theorem Compatible.detect (h : Compatible F K) {g t : GK (RatFunc F)}
    {φ : K ≃+* K} (m : Over g φ.toRingHom) (d : Over t φ.toRingHom) :
    quotient N g = quotient N t ↔ ∀ z, (h.aut N m).σ z = (h.aut N d).σ z := by
  rw [agrees_field N (h.agree m d)]
  exact ⟨fun y z => Subtype.ext (y _ z.property),fun y z hz => congrArg Subtype.val (y ⟨z,hz⟩)⟩

end CatLib.Frobenius.Gln.TameLine
