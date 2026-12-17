/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:19:03 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.AlternatingParameters
public import CatLib.Models.GradedVec.Twist.PicardDouble
public import CatLib.FusionCategory.Finiteness.MoritaParameters

/-! # Indecomposable module categories of a braided graded category -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory TwistedGradedVec SubgroupDatum SemisimpleModuleModel
open scoped IsMulCommutative Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [CommGroup G] (a : cocycles G kˣ)
  (P : SubgroupDatum (assoc a))

/-- In CatLib's forward associator convention the subgroup multiplication
is the inverse of the cochain in (63). -/
def modulePairing : P.H →* P.H →* kˣ := by
  let w := pull P.H.subtype a / boundary P.H kˣ P.ψ⁻¹
  have h : Laws w.val.1 w.val.2 := w.property
  have triv (x y z : P.H) : w.val.1 x y z = 1 := by
    change a.val.1 x y z / (boundary P.H kˣ P.ψ⁻¹).val.1 x y z = 1
    rw [P.law.boundary_inv]
    exact div_self' _
  have right (x y z : P.H) : w.val.2 x (y*z) = w.val.2 x y * w.val.2 x z := by
    simpa [triv,mul_comm] using h.hexagon_right x y z
  have left (x y z : P.H) : w.val.2 (x*y) z = w.val.2 x z * w.val.2 y z := by
    simpa [triv] using h.hexagon_left x y z
  exact MonoidHom.mk' (fun x => MonoidHom.mk' (w.val.2 x) (right x))
    (fun x y => MonoidHom.ext (left x y))

theorem modulePairing_apply (x y : P.H) :
    modulePairing a P x y = a.val.2 x y / (P.ψ x y / P.ψ y x) := by
  change a.val.2 x y / ((P.ψ y x)⁻¹ / (P.ψ x y)⁻¹) = _
  rw [inv_div_inv]

theorem modulePairing_diag (x : P.H) : modulePairing a P x x = a.val.2 x x := by
  rw [modulePairing_apply,div_self',div_one]

theorem modulePairing_polar (x y : P.H) :
    modulePairing a P x y * modulePairing a P y x = bilinear (form a) x y := by
  have h := modulePairing_diag a P (x*y)
  have r : modulePairing a P (x*y) (x*y) = (form a).val (x.val*y.val) := h
  simp only [map_mul,MonoidHom.mul_apply,PointedPicard.q_mul] at r
  apply mul_right_cancel (b := (form a).val x * (form a).val y)
  refine Eq.trans ?_ r
  rw [← show modulePairing a P x x = (form a).val x from modulePairing_diag a P x,
    ← show modulePairing a P y y = (form a).val y from modulePairing_diag a P y]
  ac_rfl

structure ModulePair (q : G → kˣ) where
  B : Subgroup G
  β : B →* B →* kˣ
  diag (x : B) : β x x = q x

def modulePair : ModulePair (form a).val := ⟨P.H,modulePairing a P,modulePairing_diag a P⟩

variable [Finite G] [IsAlgClosed k] [CharZero k]

theorem braided_admissible : P.Admissible := by
  refine ⟨inferInstance,inferInstance,fun x => (P.matches_iff_scalar P x).mpr
    ((P.pairing_invariant_iff inferInstance inferInstance).mp ?_ x)⟩
  refine ⟨P.pairing_mul inferInstance,?_⟩
  intro r b c d y _ _ p q
  have h : Laws a.val.1 a.val.2 := a.property
  have er : r = c := mul_left_cancel ((mul_comm y r).trans p)
  have eb : b = d := mul_left_cancel ((mul_comm y b).trans q)
  subst c d
  have u := (h.sectionHom r).law b y
  have v := (h.sectionHom r).law y b
  rw [mul_comm b y,mul_comm ((h.sectionHom r).c b)] at u
  exact congrArg (fun t => t * P.pairing r b) (mul_right_cancel (u.symm.trans v))

theorem modulePair_eq_iff (Q : SubgroupDatum (assoc a)) :
    modulePair a P = modulePair a Q ↔ P.Conjugate Q := by
  rw [← (braided_admissible a P).triple_eq_iff (braided_admissible a Q)]
  have same : ∀ e : P.H = Q.H, modulePair a P = modulePair a Q ↔ P.pairing = Q.pairing := by
    obtain ⟨B,ψ,h⟩ := P
    obtain ⟨C,φ,t⟩ := Q
    intro e
    change B = C at e
    subst C
    simp only [modulePair,ModulePair.mk.injEq,heq_eq_eq,true_and]
    constructor
    · intro he
      funext x y
      by_cases s : x ∈ B ∧ y ∈ B
      · let b : B := ⟨x,s.1⟩
        let c : B := ⟨y,s.2⟩
        have w := DFunLike.congr_fun (DFunLike.congr_fun he b) c
        rw [modulePairing_apply,modulePairing_apply] at w
        rw [pairing_mem _ s.1 s.2,pairing_mem _ s.1 s.2]
        exact div_right_inj.mp w
      · simp only [pairing,dite_eq_right s]
    · intro he
      refine MonoidHom.ext fun x => MonoidHom.ext fun y => ?_
      have w := congrFun (congrFun he x.val) y.val
      rw [pairing_mem _ x.property y.property,
        pairing_mem (⟨B,φ,t⟩ : SubgroupDatum (assoc a)) x.property y.property] at w
      rw [modulePairing_apply,modulePairing_apply]
      exact congrArg (fun t => a.val.2 x y / t) w
  constructor
  · intro e
    have d := congrArg ModulePair.B e
    exact DoubleTriple.ext d d ((same d).mp e)
  · intro e
    exact (same (congrArg DoubleTriple.H e)).mpr (congrArg DoubleTriple.B e)

omit [IsAlgClosed k] [CharZero k] in
theorem modulePair_surjective : Function.Surjective (modulePair a) := by
  rintro ⟨B,b,d⟩
  let w := pull B.subtype a / ofBicharacter b
  obtain ⟨j,hj⟩ := exists_boundary w (fun x =>
    div_eq_one.mpr (show a.val.2 x x = b x x from (d x).symm))
  have law : IsSubgroupAlgebraCochain a.val.1 B j⁻¹ := by
    intro x y z
    have e := congrArg (fun v : cocycles B kˣ => v.val.1 x y z) hj
    change associatorCoboundary j x y z = a.val.1 x y z / 1 at e
    rw [div_one] at e
    rw [← e]
    apply Additive.ofMul.injective
    simp only [Pi.inv_apply,associatorCoboundary,ofMul_inv,ofMul_mul,ofMul_div]
    abel
  let R : SubgroupDatum (assoc a) := ⟨B,j⁻¹,law⟩
  refine ⟨R,?_⟩
  have e : modulePairing a R = b := by
    refine MonoidHom.ext fun x => MonoidHom.ext fun y => ?_
    have r := congrArg (fun v : cocycles B kˣ => v.val.2 x y) hj
    change j y x / j x y = a.val.2 x y / b x y at r
    rw [modulePairing_apply]
    change a.val.2 x y / ((j x y)⁻¹ / (j y x)⁻¹) = _
    rw [inv_div_inv,r,div_div_cancel]
  simp only [modulePair,ModulePair.mk.injEq,heq_eq_eq]
  exact ⟨rfl,e⟩

/-- Corollary 5.2, on the actual quotient by module equivalences. -/
def moduleBijection : Classes k (Vec a) ≃ ModulePair (form a).val := by
  let f := Quotient.lift (s := conjugacy (assoc a)) (modulePair a)
    (fun P Q h => (modulePair_eq_iff a P Q).mpr h)
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨P⟩ ⟨Q⟩ h
      exact Quotient.sound ((modulePair_eq_iff a P Q).mp h)
    · intro m
      obtain ⟨P,rfl⟩ := modulePair_surjective a m
      exact ⟨Quotient.mk _ P,rfl⟩
  exact (classification (assoc a)).symm.trans (Equiv.ofBijective f b)

end CatLib.AbelianThreeCocycle
