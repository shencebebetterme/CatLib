/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:09:07 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinSectionMap
public import CatLib.Models.GradedVec.Twist.EtaleDimension

/-! # Recovering blocks from central algebra maps

Evaluation at a target block y determines a source coset xH by the
primitive idempotents of k[G/H]. On each active grade the induced map
of lines is nonzero, since the product with the inverse grade is a unit
in the chosen block. This recovers the change of bases in Lemma II.5
of Gai, Schäfer-Nameki and Warman, *Twin Algebras*.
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

/-- Every active coordinate of a section can be prescribed. -/
theorem exists_value (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω)
    (ha : P.active a x) (r : k) : ∃ v : P.transferFiber a, v.val x = r := by
  let q : G ⧸ P.H := QuotientGroup.mk x
  have act : P.active a q.out := (P.active_mul_iff a q.out (P.out_mem x)).mp
    (by simpa only [q,mul_inv_cancel_left] using ha)
  let t := P.transition a q.out (q.out⁻¹*x)
  refine ⟨P.extend h a (fun _ => r / (t : k)),?_⟩
  change (t : k) * (if _ : P.active a q.out then r / (t : k) else 0) = r
  rw [dite_eq_left act,mul_div_cancel₀ _ t.ne_zero]

/-- The primitive idempotent of the block q ∈ G/H. -/
def blockIdempotent (P : TwistedEtaleDatum ω) (n : IsNormalizedAssociator ω)
    (q : G ⧸ P.H) : P.transferFiber 1 :=
  ⟨fun x => if QuotientGroup.mk x = q then (P.unitSection n).val x else 0,
    fun x ne => (ne (P.active_one x)).elim,by
      intro x t ht
      have eq : (QuotientGroup.mk (x*t) : G ⧸ P.H) = QuotientGroup.mk x :=
        (QuotientGroup.eq.mpr (by simpa using ht : x⁻¹*(x*t) ∈ P.H)).symm
      dsimp only
      rw [eq,P.transition_unit n x ht,Units.val_one,one_mul]; rfl⟩

variable [Fintype G] {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω}
    (m : P.algebra h n ⟶ D.algebra h n)

/-- The linear map on sections of homogeneous degree a induced by m. -/
def fiberMap (a : G) : P.transferFiber a →ₗ[k] D.transferFiber a :=
  (m.hom.f.hom.app ⟨a⟩).hom

theorem fiberMap_unit : fiberMap m 1 (P.unitSection n) = D.unitSection n := by
  have eq := congrArg (fun f : 𝟙_ _ ⟶ (D.algebra h n).X =>
    f.f.hom.app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1))) (IsMonHom.one_hom m.hom)
  change fiberMap m 1 ((P.unitMap n).app ⟨1⟩ (unitVector rfl)) =
    (D.unitMap n).app ⟨1⟩ (unitVector rfl) at eq
  rwa [P.unitMap_one,D.unitMap_one] at eq

theorem fiberMap_mul {d : G} (p : a*b=d) (v : P.transferFiber a) (w : P.transferFiber b) :
    fiberMap m d (P.sectionProduct h p v w) =
      D.sectionProduct h p (fiberMap m a v) (fiberMap m b w) := by
  let l := m.hom.f.hom
  let z := pureTensor P.diagram P.diagram p v w
  have eq := congrArg (fun f : (P.algebra h n).X ⊗ (P.algebra h n).X ⟶ (D.algebra h n).X =>
    f.f.hom.app ⟨d⟩ z) (IsMonHom.mul_hom m.hom)
  change l.app _ ((P.multiplication h).app _ z) =
    (D.multiplication h).app _ ((l ⊗ₘ l).app _ z) at eq
  dsimp only [z] at eq
  erw [tensorHom_pureTensor,P.multiplication_apply,D.multiplication_apply] at eq
  exact eq

theorem fiberMap_translate (t : G) (p : a*t=t*b) (v : P.transferFiber a) :
    fiberMap m b (P.translate h t p v) = D.translate h t p (fiberMap m a v) :=
  (congrArg (fiberMap m b) (P.centerObject_transport h n t p v).symm).trans
    ((map_centralTransport m.hom t p v).trans (D.centerObject_transport h n t p _))

/-- Evaluation at the identity determines a central algebra morphism. -/
theorem hom_ext_one {m' : P.algebra h n ⟶ D.algebra h n}
    (eq : ∀ a (v : P.transferFiber a), (fiberMap m a v).val 1 = (fiberMap m' a v).val 1) :
    m = m' := by
  apply Mon.Hom.ext
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  funext y
  have e := eq _ (P.translate h y (ConjugationAction.target_eq a y) v)
  erw [fiberMap_translate m,fiberMap_translate m'] at e
  change (θ a y 1 : k) * (fiberMap m a v).val (y*1) =
    (θ a y 1 : k) * (fiberMap m' a v).val (y*1) at e
  rw [mul_one] at e
  exact mul_left_cancel₀ (θ a y 1).ne_zero e

/-- The target point y lies over x if evaluation at y kills the kernel
of evaluation at x, in every grade. -/
def LiesOver (x y : G) : Prop :=
  ∀ a (v : P.transferFiber a), v.val x = 0 → (fiberMap m a v).val y = 0

theorem exists_liesOver (y : G) : ∃ x, LiesOver m x y := by
  let d := P.blockIdempotent n
  let φ := (LinearMap.proj y).comp ((D.transferFiber 1).subtype.comp (fiberMap m 1))
  have nz : ∃ q, φ (d q) ≠ 0 := by
    by_contra! vanish
    have s : ∑ q, d q = P.unitSection n := by
      apply Subtype.ext
      funext x
      rw [Submodule.coe_sum,Finset.sum_apply]
      simp [d,blockIdempotent]
    have z : φ (P.unitSection n) = 0 := by rw [← s,map_sum]; simp [vanish]
    change (fiberMap m 1 (P.unitSection n)).val y = 0 at z
    rw [fiberMap_unit] at z
    exact (D.γ 1 1)⁻¹.ne_zero z
  obtain ⟨q,hq⟩ := nz
  refine ⟨q.out,fun a v hv => ?_⟩
  have z : P.sectionProduct h (one_mul a) (d q) v = 0 := by
    apply Subtype.ext
    funext u
    change (P.blockProduct 1 a u : k) * (d q).val u * v.val u = 0
    by_cases e : QuotientGroup.mk u = q
    · have t := QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans e.symm)
      have w := v.property.2 q.out _ t
      rw [mul_inv_cancel_left,hv,mul_zero] at w
      rw [w,mul_zero]
    · simp [d,blockIdempotent,e]
  have w := fiberMap_mul m (one_mul a) (d q) v
  rw [z,map_zero] at w
  have e := congrArg (fun f : D.transferFiber a => f.val y) w.symm
  change (D.blockProduct 1 a y : k) * φ (d q) * (fiberMap m a v).val y = 0 at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (Units.ne_zero _) hq)

variable {m}

theorem LiesOver.translate (l : LiesOver m x y) (t : G) : LiesOver m (t*x) (t*y) := by
  intro a v hv
  have e := l _ (P.translate h t (ConjugationAction.target_eq a t) v)
    (show (θ a t x : k) * v.val (t*x) = 0 by rw [hv,mul_zero])
  rw [fiberMap_translate] at e
  exact (mul_eq_zero.mp (show (θ a t y : k) * (fiberMap m a v).val (t*y) = 0 from e)).resolve_left
    (Units.ne_zero _)

theorem LiesOver.nonzero (l : LiesOver m x y) (v : P.transferFiber a) (hv : v.val x ≠ 0) :
    (fiberMap m a v).val y ≠ 0 := by
  have ha : a ∈ P.supportAt x := by
    by_contra ne
    exact hv (v.property.1 _ ne)
  obtain ⟨w,hw⟩ := P.exists_value h (P.supportAt x |>.inv_mem ha) 1
  let s := (P.blockProduct a a⁻¹ x : k) * v.val x * (P.γ 1 1 : k)
  have sn : s ≠ 0 := mul_ne_zero (mul_ne_zero (Units.ne_zero _) hv) (Units.ne_zero _)
  have e := l _ (P.sectionProduct h (mul_inv_cancel a) v w - s • P.unitSection n) (by
    change (P.blockProduct a a⁻¹ x : k) * v.val x * w.val x - s * (↑(P.γ 1 1)⁻¹ : k) = 0
    simp [s,hw,mul_assoc])
  rw [map_sub,fiberMap_mul,map_smul,fiberMap_unit] at e
  change (D.blockProduct a a⁻¹ y : k) * (fiberMap m a v).val y * (fiberMap m a⁻¹ w).val y -
    s * (↑(D.γ 1 1)⁻¹ : k) = 0 at e
  intro z
  rw [z,mul_zero,zero_mul,zero_sub,neg_eq_zero] at e
  exact mul_ne_zero sn (Units.ne_zero _) e

/-- In every active degree the induced linear map is multiplication by c(a) ∈ kˣ. -/
theorem LiesOver.coefficients (l : LiesOver m x y) :
    ∃ c : G → kˣ, ∀ a (v : P.transferFiber a), (fiberMap m a v).val y = (c a : k) * v.val x := by
  refine Classical.axiomOfChoice (β := fun _ : G => kˣ)
    (r := fun a u => ∀ v : P.transferFiber a, (fiberMap m a v).val y = (u : k) * v.val x) ?_
  intro a
  by_cases ha : P.active a x
  · obtain ⟨w,hw⟩ := P.exists_value h ha 1
    refine ⟨Units.mk0 _ (l.nonzero w (by rw [hw]; exact one_ne_zero)),fun v => ?_⟩
    have e := l a (v - v.val x • w) (by
      change v.val x - v.val x * w.val x = 0
      simp [hw])
    rw [map_sub,map_smul] at e
    change (fiberMap m a v).val y - v.val x * (fiberMap m a w).val y = 0 at e
    exact (sub_eq_zero.mp e).trans (mul_comm _ _)
  · exact ⟨1,fun v => by rw [l a v (v.property.1 _ ha),v.property.1 _ ha,mul_zero]⟩

end CatLib.TwistedEtaleDatum
