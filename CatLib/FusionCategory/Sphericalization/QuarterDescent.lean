/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:11:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterRigid
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Spherical structures on the order-four cover

The two normalized lifts of the unit differ by the square of the lift with
phase `i`. A spherical pivot therefore has the same underlying component on
both signs of every normalized lift. Splitting a map into the two eigenspaces
of the channel involution gives naturality downstairs, including on tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarterCover

open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Naturality of a pivot applied to its own component gives the double-dual
identity needed to lift the pivot through the forgetful functor. -/
def liftComponent (p : PivotalStructure C) (A : Cover C) :
    A ≅ (doubleDual (Cover C)).obj A :=
  isoMk (p.iso.app A.obj) (by
    have h : p.iso.hom.app ((doubleDual C).obj A.obj) =
        (doubleDual C).map (p.iso.hom.app A.obj) :=
      (cancel_epi (p.iso.hom.app A.obj)).mp (p.iso.hom.naturality (p.iso.hom.app A.obj))
    change p.iso.hom.app A.obj ≫ (doubleDual C).map A.lift.hom =
      A.lift.hom ≫ (doubleDual C).map (p.iso.hom.app A.obj)
    rw [← h]
    exact (p.iso.hom.naturality A.lift.hom).symm)

/-- Pull back any pivotal structure of the base to the order-four cover. -/
def liftPivot (p : PivotalStructure C) : PivotalStructure (Cover C) where
  iso := NatIso.ofComponents (liftComponent p) fun f => Subtype.ext (p.iso.hom.naturality f.1)
  tensor A B := Subtype.ext (p.tensor A.obj B.obj)

theorem liftPivot_spherical {p : PivotalStructure C} (h : p.IsSpherical) :
    (liftPivot p).IsSpherical := by
  intro A
  apply End.ext
  exact (forget C).map_injective (congrArg End.asHom (h A.obj))

variable (p : PivotalStructure (Cover C))

/-- The isomorphism in the base underlying a pivot component. -/
def component (A : Cover C) : A.obj ≅ (doubleDual C).obj A.obj :=
  (forget C).mapIso (p.iso.app A)

theorem component_natural {A B : Cover C} (f : A.obj ⟶ B.obj)
    (hf : f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f) :
    f ≫ (component p B).hom = (component p A).hom ≫ (doubleDual C).map f :=
  congrArg (fun g => (forget C).map g) (p.iso.hom.naturality (show A ⟶ B from ⟨f, hf⟩))

theorem component_tensor (A B : Cover C) :
    (component p (A ⊗ B)).hom =
      ((component p A).hom ⊗ₘ (component p B).hom) ≫ (doubleDualTensor A.obj B.obj).hom :=
  congrArg (fun g => (forget C).map g) (p.tensor A B)

theorem component_balanced (hp : p.IsSpherical) (A : Cover C) :
    FusionCenter.Balanced (component p A) := by
  have h := (hp A).trans (congrArg leftQuantumTrace
    (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) A))
  apply End.ext
  exact congrArg (fun g => (forget C).map (End.asHom g)) h

variable (C) in
/-- The lift `(𝟙,i)` whose square changes the sign. -/
def quarterTurn : Cover C := odd ⟨𝟙_ C, BalancedCover.lift C (𝟙_ C)⟩

variable (C) in
/-- The sign object of the sphericalization inside the order-four cover. -/
def sign : Cover C := even ⟨𝟙_ C, (BalancedCover.lift C (𝟙_ C)).opposite⟩

theorem quarterTurn_lift :
    (quarterTurn C).lift.hom = Complex.I • (doubleDualUnit (C := C)).hom := by
  rw [← BalancedCover.lift_unit C]
  rfl

theorem sign_lift :
    (sign C).lift.hom = (-1 : ℂ) • (doubleDualUnit (C := C)).hom := by
  rw [← BalancedCover.lift_unit C]
  rfl

omit [Fintype (SimpleClass C)] in
private theorem scale_left {X : C} (x : X ≅ (doubleDual C).obj X) (a b : ℂ) :
    (λ_ X).hom ≫ ((a * b) • x.hom) =
      (((a • (doubleDualUnit (C := C)).hom) ⊗ₘ (b • x.hom)) ≫ (doubleDualTensor (𝟙_ C) X).hom) ≫
        (doubleDual C).map (λ_ X).hom := by
  rw [Linear.comp_smul, Pairings.lift_left_unitor x]
  simp only [Iso.trans_hom, tensorIso_hom, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]

variable (C) in
/-- Tensoring two copies of the quarter turn gives the sign object. -/
def quarterTurnSquare : quarterTurn C ⊗ quarterTurn C ≅ sign C :=
  isoMk (λ_ (𝟙_ C)) (by
    change (λ_ (𝟙_ C)).hom ≫ (sign C).lift.hom =
      (((quarterTurn C).lift.hom ⊗ₘ (quarterTurn C).lift.hom) ≫ _) ≫ _
    rw [sign_lift, quarterTurn_lift]
    simpa only [Complex.I_mul_I] using! scale_left (doubleDualUnit (C := C)) Complex.I Complex.I)

/-- On the quarter turn, a spherical pivot has underlying component
`c • δ₁` with `c² = 1`, by independence of the squared norm of the unit. -/
private theorem quarterTurn_scalar (hp : p.IsSpherical) :
    ∃ c : ℂ, c * c = 1 ∧ (component p (quarterTurn C)).hom =
      c • (doubleDualUnit (C := C)).hom := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let u := (BalancedCover.comparison (C := C)).app (𝟙_ C)
  let v : 𝟙_ C ≅ (doubleDual C).obj (𝟙_ C) := component p (quarterTurn C)
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (v.hom ≫ u.inv)
  have hv : v.hom = c • u.hom := by simpa [Linear.smul_comp] using (hc =≫ u.hom).symm
  refine ⟨c, ?_, hv.trans (congrArg (c • ·) BalancedCover.comparison_unit)⟩
  have e := squaredNormOfIso_independent ℂ v u
  rw [squaredNorm_of_balanced ℂ (show FusionCenter.Balanced v from
      component_balanced p hp (quarterTurn C)),
    squaredNorm_of_balanced ℂ (show FusionCenter.Balanced u from
      BalancedCover.balanced_simple (𝟙_ C)), hv] at e
  change (quantumDimensionLinear ℂ _ (c • u.hom)) ^ 2 = _ at e
  rw [map_smul, smul_eq_mul, mul_pow] at e
  rw [← sq]
  exact mul_right_cancel₀ (pow_ne_zero 2 (simple_quantumDimension_ne_zero (X := 𝟙_ C) ℂ u))
    (e.trans (one_mul _).symm)

/-- A spherical pivot acts on the sign object as it does on the unit. -/
theorem component_sign (hp : p.IsSpherical) :
    (component p (sign C)).hom = (doubleDualUnit (C := C)).hom := by
  obtain ⟨c,hc,h⟩ := quarterTurn_scalar p hp
  have nat := component_natural p (A := quarterTurn C ⊗ quarterTurn C) (B := sign C)
    (λ_ (𝟙_ C)).hom (quarterTurnSquare C).hom.2
  rw [component_tensor, h] at nat
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  exact nat.trans (by simpa only [hc, one_smul] using!
    (scale_left (doubleDualUnit (C := C)) c c).symm)

local notation "δ" => SphericalCover.fourthSquare (BalancedCover.comparison (C := C))

/-- Include a normalized lift in the even part. -/
def normalized {X : C} (s : NormalizedLift X ((δ).app X)) : Cover C := even ⟨X, s⟩

/-- Tensoring by the sign object negates a normalized lift. -/
def signTensor {X : C} (s : NormalizedLift X ((δ).app X)) :
    sign C ⊗ normalized s ≅ normalized s.opposite :=
  isoMk (λ_ X) (by
    change (λ_ X).hom ≫ s.opposite.1.hom =
      (((sign C).lift.hom ⊗ₘ s.1.hom) ≫ (doubleDualTensor (𝟙_ C) X).hom) ≫ _
    rw [sign_lift, NormalizedLift.opposite_hom]
    simpa only [mul_one, one_smul] using! scale_left s.1 (-1) 1)

theorem component_opposite (hp : p.IsSpherical) {X : C} (s : NormalizedLift X ((δ).app X)) :
    (component p (normalized s.opposite)).hom = (component p (normalized s)).hom := by
  have nat := component_natural p (A := sign C ⊗ normalized s) (B := normalized s.opposite)
    (λ_ X).hom (signTensor s).hom.2
  rw [component_tensor, component_sign p hp] at nat
  apply (cancel_epi (λ_ X).hom).mp
  exact nat.trans (Pairings.lift_left_unitor (component p (normalized s))).symm

/-- Each map is the sum of one intertwiner for `s` and one for its opposite.
The two components upstairs agree, so their naturality extends to every map. -/
theorem component_natural_all (hp : p.IsSpherical) {X Y : C}
    (s : NormalizedLift X ((δ).app X)) (t : NormalizedLift Y ((δ).app Y)) (f : X ⟶ Y) :
    f ≫ (component p (normalized t)).hom =
      (component p (normalized s)).hom ≫ (doubleDual C).map f := by
  let T := channelOperator s t
  have h := signed_eigenspaces_isCompl T (channelOperator_involutive s t)
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show f ∈ T.eigenspace 1 ⊔ T.eigenspace (-1) by rw [h.sup_eq_top]; exact Submodule.mem_top)
  have pos := component_natural p (A := normalized s) (B := normalized t) a
    ((mem_positive_channels s t a).mp ha)
  have neg : b ≫ t.1.hom = s.opposite.1.hom ≫ (doubleDual C).map b := by
    have he : s.1.hom ≫ (doubleDual C).map b ≫ t.1.inv = (-1 : ℂ) • b :=
      Module.End.mem_eigenspace_iff.mp hb
    rw [← Category.assoc, Iso.comp_inv_eq, Linear.smul_comp] at he
    rw [NormalizedLift.opposite_hom, Linear.smul_comp, he, smul_smul, neg_one_mul, neg_neg, one_smul]
  have minus := component_natural p (A := normalized s.opposite) (B := normalized t) b neg
  rw [component_opposite p hp] at minus
  rw [Preadditive.add_comp, Functor.map_add, Preadditive.comp_add, pos, minus]

/-- The descended pivot uses the fixed balanced lift on each object. Its tensor
law follows by comparing the fixed lift of a product with the tensor lift. -/
def descend (hp : p.IsSpherical) : PivotalStructure C where
  iso := NatIso.ofComponents (fun X => component p (normalized (BalancedCover.lift C X)))
    fun {X Y} f => component_natural_all p hp (BalancedCover.lift C X) (BalancedCover.lift C Y) f
  tensor X Y := by
    let s := BalancedCover.lift C X
    let t := BalancedCover.lift C Y
    let u := s.tensor BalancedCover.fourthDual_monoidal t
    have eq := component_natural_all p hp u (BalancedCover.lift C (X ⊗ Y)) (𝟙 _)
    erw [Category.id_comp, (doubleDual C).map_id (X ⊗ Y), Category.comp_id] at eq
    exact eq.trans (component_tensor p (normalized s) (normalized t))

theorem descend_spherical (hp : p.IsSpherical) : (descend p hp).IsSpherical := by
  intro X
  have h := component_balanced p hp (normalized (BalancedCover.lift C X))
  unfold PivotalStructure.dim
  rw [pivotal_dual_component _ (Iso.ext (pivotal_unit_component _)) X]
  exact h

/-- The order-four cover admits a spherical structure precisely when the
original fusion category does (Lin–Wang–Zheng, Theorem 3.1). -/
theorem spherical_iff : AdmitsSphericalStructure (Cover C) ↔ AdmitsSphericalStructure C := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨descend q hq, descend_spherical q hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨liftPivot q, liftPivot_spherical hq⟩

end CatLib.QuarterCover
