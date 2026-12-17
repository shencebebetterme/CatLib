/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.TwoSummandAlgebra
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient
public import CatLib.FusionCategory.Center.Trace
public import CatLib.FusionCategory.Indicators.WindingArithmetic
public import CatLib.RepresentationTheory.IntegralCharacterRatio

/-! # The central multiplication in Appendix A

Balancing and the two braiding traces force commutativity even before
associativity is imposed. Projectivity of simple objects transfers the
identity on incoming morphisms to outgoing morphisms. The same finite-order
trace argument applies to cyclic pivotal rotation. The modular trace
evaluations themselves are inputs to these implications.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory BraidedCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Braiding

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [BraidedCategory C] {U A : C}

omit [MonoidalPreadditive C] [BraidedCategory C] in
private theorem map_ext (F : C ⥤ C) [F.Additive]
    {u : 𝟙_ C ⟶ A} {i : U ⟶ A} {e : A ⟶ 𝟙_ C} {π : A ⟶ U}
    (total : e ≫ u + π ≫ i = 𝟙 A) {Y : C} {f g : F.obj A ⟶ Y}
    (l : F.map u ≫ f = F.map u ≫ g) (r : F.map i ≫ f = F.map i ≫ g) :
    f = g := by
  have h := congrArg F.map total
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, l, r]

/-- The braiding commutes with every unital product when it fixes the
two channels. The product need not be associative. -/
theorem commutes_of_channels
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    {u : 𝟙_ C ⟶ A} {i : U ⟶ A} {e : A ⟶ 𝟙_ C} {π : A ⟶ U}
    (total : e ≫ u + π ≫ i = 𝟙 A)
    (m : A ⊗ A ⟶ A) (l : u ▷ A ≫ m = (λ_ A).hom) (r : A ◁ u ≫ m = (ρ_ A).hom) :
    (β_ A A).hom ≫ m = m := by
  have left : u ▷ A ≫ (β_ A A).hom ≫ m = u ▷ A ≫ m := by
    rw [braiding_naturality_left_assoc, braiding_tensorUnit_left, r, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, l]
  have right : A ◁ u ≫ (β_ A A).hom ≫ m = A ◁ u ≫ m := by
    rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, l, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, r]
  have both : (i ⊗ₘ i) ≫ (β_ A A).hom ≫ m = (i ⊗ₘ i) ≫ m := by
    rw [braiding_naturality_assoc]
    let g := (i ⊗ₘ i) ≫ m
    have eq : g = (g ≫ e) ≫ u + (g ≫ π) ≫ i := by
      rw [Category.assoc g e u, Category.assoc g π i, ← Preadditive.comp_add, total, Category.comp_id]
    change (β_ U U).hom ≫ g = g
    rw [eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc _ (g ≫ π),
      fixed₀, fixed₁]
  apply map_ext (tensorRight A) total left
  apply map_ext (tensorLeft U) total
  · change U ◁ u ≫ i ▷ A ≫ _ = U ◁ u ≫ i ▷ A ≫ _
    rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc i u m, MonoidalCategory.tensorHom_def,
      Category.assoc, Category.assoc, right]
  · simpa only [tensorHom_def', Category.assoc] using! both

end Braiding

section Trace
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Finite-order operators with full trace are the identity. -/
theorem identity_of_full_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) {n : ℕ} (pos : 0 < n)
    (period : T ^ n = 1) (tr : LinearMap.trace ℂ V T = Module.finrank ℂ V) : T = 1 := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact Subsingleton.elim _ _
  simpa using FiniteGroupCharacter.scalar_of_integral_normalized_trace T pos period
    (one_ne_zero : (1 : ℂ) ≠ 0) isIntegral_one (by simpa using tr)

/-- Proposition A.1, cyclic pivotal rotation from the third indicator.
The cube relation is the categorical rotation theorem. -/
theorem propositionA1_rotation (p : PivotalStructure C) (U : C)
    (tr : LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p U 2) = 2)
    (dim : Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject U 3) = 2) :
    cyclicRotationLinear ℂ p U 2 = 1 := by
  apply identity_of_full_trace _ (by decide : 0 < 2+1)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) U 2)
  simpa [dim] using tr

variable [BraidedCategory C] (θ : BraidingTwist C) {U V : C}

/-- Balancing gives an involution on each incoming channel with trivial twist. -/
theorem braiding_involution (hu : θ.θ.hom.app U = 𝟙 U) (hv : θ.θ.hom.app V = 𝟙 V) :
    (Linear.rightComp ℂ V (β_ U U).hom : Module.End ℂ (V ⟶ U ⊗ U)) ^ 2 = 1 := by
  ext f
  change (f ≫ (β_ U U).hom) ≫ (β_ U U).hom = f
  have h := θ.θ.hom.naturality f
  change f ≫ θ.θ.hom.app (U ⊗ U) = θ.θ.hom.app V ≫ f at h
  rw [θ.tensor, hu, hv, id_tensorHom_id, Category.comp_id] at h
  rw [Category.assoc]
  exact h.trans (Category.id_comp f)

/-- A full trace on the incoming channel gives the identity on the outgoing
channel. A nonzero discrepancy would split onto the simple target. -/
theorem fixes_outgoing [Simple V] (hu : θ.θ.hom.app U = 𝟙 U) (hv : θ.θ.hom.app V = 𝟙 V)
    (tr : LinearMap.trace ℂ _ (Linear.rightComp ℂ V (β_ U U).hom) =
      Module.finrank ℂ (V ⟶ U ⊗ U)) (f : U ⊗ U ⟶ V) :
    (β_ U U).hom ≫ f = f := by
  have fixed := identity_of_full_trace _ (by decide : 0 < 2)
    (braiding_involution θ hu hv) tr
  have all (g : V ⟶ U ⊗ U) : g ≫ (β_ U U).hom = g := LinearMap.congr_fun fixed g
  by_contra ne
  let d := (β_ U U).hom ≫ f - f
  let : Epi d := epi_of_nonzero_to_simple (sub_ne_zero.mpr ne)
  let : Projective V := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) _
  apply id_nonzero V
  rw [← Projective.factorThru_comp (𝟙 V) d]
  change Projective.factorThru (𝟙 V) d ≫ ((β_ U U).hom ≫ f - f) = 0
  rw [Preadditive.comp_sub, ← Category.assoc, all, sub_self]

/-- Proposition A.1, commutativity from the two numerical trace values. -/
theorem propositionA1_commutative [Simple U] (hu : θ.θ.hom.app U = 𝟙 U)
    (d₀ : Module.finrank ℂ (𝟙_ C ⟶ U ⊗ U) = 1)
    (d₁ : Module.finrank ℂ (U ⟶ U ⊗ U) = 2)
    (t₀ : LinearMap.trace ℂ _ (Linear.rightComp ℂ (𝟙_ C) (β_ U U).hom) = 1)
    (t₁ : LinearMap.trace ℂ _ (Linear.rightComp ℂ U (β_ U U).hom) = 2)
    (m : ((𝟙_ C) ⊞ U) ⊗ ((𝟙_ C) ⊞ U) ⟶ (𝟙_ C) ⊞ U)
    (l : biprod.inl ▷ _ ≫ m = (λ_ _).hom) (r : _ ◁ biprod.inl ≫ m = (ρ_ _).hom) :
    (β_ _ _).hom ≫ m = m := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact commutes_of_channels
    (fixes_outgoing θ hu (FusionCenter.twist_tensorUnit θ) (by simpa [d₀] using t₀))
    (fixes_outgoing θ hu hu (by simpa [d₁] using t₁))
    (biprod.total (X := 𝟙_ C) (Y := U)) m l r

end Trace

section Quadratic
variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] {U : C}

/-- Quadratic part of equation (2). -/
def Q (t : U ⊗ U ⟶ U) : (U ⊗ U) ⊗ U ⟶ U :=
  t ▷ U ≫ t - (α_ U U U).hom ≫ U ◁ t ≫ t

/-- Constant part of equation (2). -/
def K (p : U ⊗ U ⟶ 𝟙_ C) : (U ⊗ U) ⊗ U ⟶ U :=
  (α_ U U U).hom ≫ U ◁ p ≫ (ρ_ U).hom - p ▷ U ≫ (λ_ U).hom

/-- Proposition A.2, equation (2) is necessary for associativity. -/
theorem propositionA2_equation {A : Mon C} (S : TwoSummandAlgebra.Splitting A U) :
    Q S.trivalent = K S.cap := by
  unfold Q K
  rw [← neg_sub, ← S.difference, neg_sub]

end Quadratic

section Sufficiency
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {U A : C}

/-- The constant in (2) is nonzero by the same rigidity argument used
to compare multiplications on two-summand algebras. -/
theorem K_ne_zero [Simple U] (dim : 1 < fusionFPDim ℂ U)
    {p : U ⊗ U ⟶ 𝟙_ C} (nz : p ≠ 0) : K p ≠ 0 :=
  sub_ne_zero.mpr (TwoSummandAlgebra.adjacent_ne ℂ dim nz).symm

/-- The scalar associativity equation follows from the two braiding
channels by the hexagon. The cap identifies `U` with its dual, so the
first two legs of any scalar-output triple may also be exchanged. -/
theorem scalar_associativity [BraidedCategory C] [Simple U]
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    (p : U ⊗ U ⟶ 𝟙_ C) (t : U ⊗ U ⟶ U) :
    t ▷ U ≫ p = (α_ U U U).hom ≫ U ◁ t ≫ p := by
  by_cases z : p = 0
  · simp [z]
  let v := tensorRightHomEquiv U U (Uᘁ) (𝟙_ C) p
  have vn : v ≠ 0 :=
    (map_ne_zero_iff (tensorRightHomLinearEquiv ℂ U U (Uᘁ) (𝟙_ C))
      (LinearEquiv.injective _)).mpr z
  let : Simple (Uᘁ : C) := simple_rightDual ℂ _
  let : Simple ((𝟙_ C) ⊗ (Uᘁ : C)) := Simple.of_iso (λ_ (Uᘁ : C))
  let : IsIso v := isIso_of_hom_simple vn
  have move (g : (U ⊗ U) ⊗ U ⟶ 𝟙_ C) : (β_ U U).hom ▷ U ≫ g = g := by
    let E := tensorRightHomEquiv (U ⊗ U) U (Uᘁ) (𝟙_ C)
    have w : (β_ U U).hom ≫ E g = E g :=
      (cancel_mono (inv v)).mp (by rw [Category.assoc, fixed₁])
    have h := congrArg E.symm w
    dsimp only [E] at h
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply] at h
    exact h
  have h := braiding_naturality_left t U =≫ p
  rw [Category.assoc, fixed₀, Category.assoc, braiding_tensor_left_hom,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    move, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, fixed₁] at h
  exact h

private theorem assoc_ext
    {u : 𝟙_ C ⟶ A} {i : U ⟶ A} {e : A ⟶ 𝟙_ C} {π : A ⟶ U}
    (total : e ≫ u + π ≫ i = 𝟙 A)
    (m : A ⊗ A ⟶ A) (l : u ▷ A ≫ m = (λ_ A).hom) (r : A ◁ u ≫ m = (ρ_ A).hom)
    (h : (((i ⊗ₘ i) ≫ m) ⊗ₘ i) ≫ m = (α_ U U U).hom ≫ (i ⊗ₘ ((i ⊗ₘ i) ≫ m)) ≫ m) :
    m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m := by
  let L := m ▷ A ≫ m
  let R := (α_ A A A).hom ≫ A ◁ m ≫ m
  have a : (u ▷ A) ▷ A ≫ L = (u ▷ A) ▷ A ≫ R := by
    dsimp only [L, R]
    rw [← comp_whiskerRight_assoc, l, leftUnitor_whiskerRight_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, l, leftUnitor_naturality]
  have b : (A ◁ u) ▷ A ≫ L = (A ◁ u) ▷ A ≫ R := by
    dsimp only [L, R]
    rw [← comp_whiskerRight_assoc, r, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, l, triangle_assoc]
  have c : (A ⊗ A) ◁ u ≫ L = (A ⊗ A) ◁ u ≫ R := by
    dsimp only [L, R]
    rw [whisker_exchange_assoc, r, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, r, ← rightUnitor_tensor_hom_assoc, rightUnitor_naturality]
  have d : ((i ⊗ₘ i) ⊗ₘ i) ≫ L = ((i ⊗ₘ i) ⊗ₘ i) ≫ R := by
    dsimp only [L, R]
    rw [tensorHom_comp_whiskerRight_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, h]
  apply map_ext ((tensorRight A) ⋙ (tensorRight A)) total a
  apply map_ext ((tensorLeft U) ⋙ (tensorRight A)) total
  · change (U ◁ u) ▷ A ≫ (i ▷ A) ▷ A ≫ L = (U ◁ u) ▷ A ≫ (i ▷ A) ▷ A ≫ R
    rw [← comp_whiskerRight_assoc _ _ _ L, ← comp_whiskerRight_assoc _ _ _ R, whisker_exchange,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, b]
  apply map_ext (tensorLeft (U ⊗ U)) total
  · have z : ((i ⊗ₘ i) ⊗ₘ u) ≫ L = ((i ⊗ₘ i) ⊗ₘ u) ≫ R := by
      rw [MonoidalCategory.tensorHom_def _ u, Category.assoc, Category.assoc, c]
    simpa only [tensorHom_def', comp_whiskerRight, Category.assoc] using! z
  · simpa only [tensorHom_def', comp_whiskerRight, Category.assoc] using! d

/-- The two output equations suffice to check associativity also in a
nonbraided category. -/
theorem associative_of_two_equations
    {u : 𝟙_ C ⟶ A} {i : U ⟶ A} {e : A ⟶ 𝟙_ C} {π : A ⟶ U}
    (total : e ≫ u + π ≫ i = 𝟙 A)
    (m : A ⊗ A ⟶ A) (l : u ▷ A ≫ m = (λ_ A).hom) (r : A ◁ u ≫ m = (ρ_ A).hom)
    (p : U ⊗ U ⟶ 𝟙_ C) (t : U ⊗ U ⟶ U)
    (product : (i ⊗ₘ i) ≫ m = p ≫ u + t ≫ i)
    (unitEq : t ▷ U ≫ p = (α_ U U U).hom ≫ U ◁ t ≫ p)
    (eq : Q t = K p) :
    m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m := by
  apply assoc_ext total m l r
  have left : (((i ⊗ₘ i) ≫ m) ⊗ₘ i) ≫ m =
      (t ▷ U ≫ p) ≫ u + (p ▷ U ≫ (λ_ U).hom + t ▷ U ≫ t) ≫ i := by
    have add {Y : C} (f g : Y ⟶ A) :
        (f + g) ⊗ₘ i = (f ⊗ₘ i) + (g ⊗ₘ i) := by
      simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    rw [product, add, Preadditive.add_comp, ← whiskerRight_comp_tensorHom_assoc,
      ← whiskerRight_comp_tensorHom_assoc t, tensorHom_def'_assoc u i, l,
      leftUnitor_naturality, product]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    abel
  have right : (i ⊗ₘ ((i ⊗ₘ i) ≫ m)) ≫ m =
      (U ◁ t ≫ p) ≫ u + (U ◁ p ≫ (ρ_ U).hom + U ◁ t ≫ t) ≫ i := by
    have add {Y : C} (f g : Y ⟶ A) :
        i ⊗ₘ (f + g) = (i ⊗ₘ f) + (i ⊗ₘ g) := by
      simp only [tensorHom_def', MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    rw [product, add, Preadditive.add_comp, ← whiskerLeft_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc i t, tensorHom_def_assoc i u, r,
      rightUnitor_naturality, product]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    abel
  have qq : p ▷ U ≫ (λ_ U).hom + t ▷ U ≫ t =
      (α_ U U U).hom ≫ (U ◁ p ≫ (ρ_ U).hom + U ◁ t ≫ t) := by
    rw [Preadditive.comp_add, add_comm]
    exact sub_eq_sub_iff_add_eq_add.mp eq
  rw [left, right, unitEq, qq]
  simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- A unital associative product from its scalar and trivalent components. -/
theorem algebra_of_two_equations
    (p : U ⊗ U ⟶ 𝟙_ C) (t : U ⊗ U ⟶ U)
    (unitEq : t ▷ U ≫ p = (α_ U U U).hom ≫ U ◁ t ≫ p)
    (eq : Q t = K p) :
    ∃ M : MonObj ((𝟙_ C) ⊞ U), M.one = biprod.inl ∧
      (biprod.inr ⊗ₘ biprod.inr) ≫ M.mul = p ≫ biprod.inl + t ≫ biprod.inr := by
  let B := (𝟙_ C) ⊞ U
  let u : 𝟙_ C ⟶ B := biprod.inl
  let i : U ⟶ B := biprod.inr
  let e : B ⟶ 𝟙_ C := biprod.fst
  let π : B ⟶ U := biprod.snd
  have total : e ≫ u + π ≫ i = 𝟙 B := biprod.total
  let m : B ⊗ B ⟶ B := e ▷ B ≫ (λ_ B).hom + (π ⊗ₘ e) ≫ (ρ_ U).hom ≫ i +
    (π ⊗ₘ π) ≫ (p ≫ u + t ≫ i)
  have l : u ▷ B ≫ m = (λ_ B).hom := by
    dsimp only [m]
    rw [Preadditive.comp_add, Preadditive.comp_add, ← comp_whiskerRight_assoc,
      whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc]
    simp [e, π, u, MonoidalCategory.tensorHom_def]
  have r : B ◁ u ≫ m = (ρ_ B).hom := by
    dsimp only [m]
    rw [Preadditive.comp_add, Preadditive.comp_add, whisker_exchange_assoc,
      leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc,
      whiskerLeft_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      show u ≫ π = 0 from biprod.inl_snd, show u ≫ e = 𝟙 _ from biprod.inl_fst,
      tensorHom_id, rightUnitor_naturality_assoc, tensorHom_def' π (0 : 𝟙_ C ⟶ U)]
    simp only [MonoidalPreadditive.whiskerLeft_zero, zero_comp, add_zero,
      ← Preadditive.comp_add, total, Category.comp_id]
  have product : (i ⊗ₘ i) ≫ m = p ≫ u + t ≫ i := by
    dsimp only [m]
    rw [Preadditive.comp_add, Preadditive.comp_add, tensorHom_comp_whiskerRight_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp [i, e, π, MonoidalCategory.tensorHom_def]
  let M : MonObj B := {
    one := u
    mul := m
    one_mul := l
    mul_one := r
    mul_assoc := associative_of_two_equations total m l r p t product unitEq eq }
  exact ⟨M, rfl, product⟩

/-- For a unital product with scalar and trivalent components `p,t`,
equation (2) suffices for associativity once the braiding fixes the two
channels. The scalar-output equation is derived from the hexagon. -/
theorem propositionA2_associative [BraidedCategory C] [Simple U]
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    {u : 𝟙_ C ⟶ A} {i : U ⟶ A} {e : A ⟶ 𝟙_ C} {π : A ⟶ U}
    (total : e ≫ u + π ≫ i = 𝟙 A)
    (m : A ⊗ A ⟶ A) (l : u ▷ A ≫ m = (λ_ A).hom) (r : A ◁ u ≫ m = (ρ_ A).hom)
    (p : U ⊗ U ⟶ 𝟙_ C) (t : U ⊗ U ⟶ U)
    (product : (i ⊗ₘ i) ≫ m = p ≫ u + t ≫ i) (eq : Q t = K p) :
    m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m :=
  associative_of_two_equations total m l r p t product (scalar_associativity fixed₀ fixed₁ p t) eq

/-- A solution of (2) produces an actual commutative algebra on the
biproduct with the prescribed multiplication on the nonunit summand. -/
theorem propositionA2_algebra [BraidedCategory C] [Simple U]
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    (p : U ⊗ U ⟶ 𝟙_ C) (t : U ⊗ U ⟶ U) (eq : Q t = K p) :
    ∃ M : MonObj ((𝟙_ C) ⊞ U), M.one = biprod.inl ∧
      (biprod.inr ⊗ₘ biprod.inr) ≫ M.mul = p ≫ biprod.inl + t ≫ biprod.inr ∧
      (β_ _ _).hom ≫ M.mul = M.mul := by
  obtain ⟨M, u, h⟩ :=
    algebra_of_two_equations p t (scalar_associativity fixed₀ fixed₁ p t) eq
  exact ⟨M, u, h, commutes_of_channels fixed₀ fixed₁
    (biprod.total (X := 𝟙_ C) (Y := U)) M.mul
    (by rw [← u]; exact M.one_mul) (by rw [← u]; exact M.mul_one)⟩

open MonObj

/-- A nonzero right ideal must project onto the unit. Otherwise it lies
in the second summand and annihilates the cap, which is impossible.
Once the ideal contains the unit, it is the entire algebra. -/
theorem simple_regular_of_cap [Simple U] {B : Mon C} (S : TwoSummandAlgebra.Splitting B U)
    (dim : 1 < fusionFPDim ℂ U) (nz : S.cap ≠ 0) :
    Simple (RightModules.regular B.X) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have nonzero : 𝟙 B.X ≠ 0 := by
    intro z
    exact id_nonzero U (by rw [← S.inc_proj, ← Category.id_comp S.proj, z, zero_comp, comp_zero])
  apply Frobenius.SimpleQuotient.regular_simple ℂ B.X nonzero
  intro Y j _ nj ideal
  obtain ⟨a, ha⟩ := ideal
  have su : j ≫ S.scalar ≠ 0 := by
    intro van
    have hj : (j ≫ S.proj) ≫ S.inc = j := by
      have h := congrArg (j ≫ ·) S.total
      rw [Preadditive.comp_add, ← Category.assoc, van, zero_comp, zero_add,
        Category.comp_id, ← Category.assoc] at h
      exact h
    have np : j ≫ S.proj ≠ 0 := fun z => nj (by rw [← hj, z, zero_comp])
    let : Epi (j ≫ S.proj) := epi_of_nonzero_to_simple np
    let : Projective U := FusionCategory.projective ℂ U
    let f := Projective.factorThru (𝟙 U) (j ≫ S.proj)
    have hf : f ≫ j = S.inc := by
      have h := Projective.factorThru_comp (𝟙 U) (j ≫ S.proj) =≫ S.inc
      rw [Category.assoc, hj, Category.id_comp] at h
      exact h
    apply nz
    unfold TwoSummandAlgebra.Splitting.cap
    rw [← hf, tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc,
      ← Category.assoc (j ▷ B.X), ← ha, Category.assoc, van, comp_zero, comp_zero, comp_zero]
  let : Epi (j ≫ S.scalar) := epi_of_nonzero_to_simple su
  let : Projective (𝟙_ C) := FusionCategory.projective ℂ _
  let g := Projective.factorThru (𝟙 (𝟙_ C)) (j ≫ S.scalar)
  have hg : g ≫ j = η[B.X] := by
    have z : g ≫ j ≫ S.proj = 0 := by
      by_contra ne
      let : IsIso (g ≫ j ≫ S.proj) := isIso_of_hom_simple ne
      exact dim.ne ((fusionFPDim_unit (C := C) ℂ).symm.trans
        (fusionFPDim_iso ℂ (asIso (g ≫ j ≫ S.proj))))
    have h : g ≫ j ≫ S.scalar = 𝟙 _ := Projective.factorThru_comp _ _
    rw [← Category.comp_id (g ≫ j), ← S.total, Preadditive.comp_add,
      ← Category.assoc _ S.scalar, ← Category.assoc _ S.proj, Category.assoc g j S.scalar,
      Category.assoc g j S.proj, z, h, zero_comp, add_zero, Category.id_comp]
  apply epi_of_epi_fac (g := j) (f := g ▷ B.X ≫ a) (h := (λ_ B.X).hom)
  rw [Category.assoc, ha, ← comp_whiskerRight_assoc, hg, MonObj.one_mul]

/-- A nonzero cap produces an algebra with simple regular module. We
return the splitting so that its normalization can also be used in
the uniqueness argument. -/
theorem regular_of_two_equations [Simple U]
    (dim : 1 < fusionFPDim ℂ U)
    (p : U ⊗ U ⟶ 𝟙_ C) (nz : p ≠ 0) (t : U ⊗ U ⟶ U)
    (unitEq : t ▷ U ≫ p = (α_ U U U).hom ≫ U ◁ t ≫ p)
    (eq : Q t = K p) :
    ∃ B : Mon C, ∃ S : TwoSummandAlgebra.Splitting B U,
      S.cap = p ∧ S.trivalent = t ∧ Simple (RightModules.regular B.X) := by
  obtain ⟨M, u, h⟩ := algebra_of_two_equations p t unitEq eq
  let B := Mon.mk ((𝟙_ C) ⊞ U)
  let S : TwoSummandAlgebra.Splitting B U := ⟨Iso.refl _, (Category.comp_id _).trans u⟩
  have hp : S.cap = p := by
    change ((biprod.inr ≫ 𝟙 _) ⊗ₘ (biprod.inr ≫ 𝟙 _)) ≫ M.mul ≫ (𝟙 _ ≫ biprod.fst) = _
    rw [Category.comp_id, Category.id_comp, ← Category.assoc, h]
    simp
  have ht : S.trivalent = t := by
    change ((biprod.inr ≫ 𝟙 _) ⊗ₘ (biprod.inr ≫ 𝟙 _)) ≫ M.mul ≫ (𝟙 _ ≫ biprod.snd) = _
    rw [Category.comp_id, Category.id_comp, ← Category.assoc, h]
    simp
  exact ⟨B, S, hp, ht, simple_regular_of_cap S dim (hp ▸ nz)⟩

/-- Every solution with nonzero cap gives a connected étale algebra. -/
theorem propositionA2_etale [BraidedCategory C] [Simple U]
    (dim : 1 < fusionFPDim ℂ U)
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    (p : U ⊗ U ⟶ 𝟙_ C) (nz : p ≠ 0) (t : U ⊗ U ⟶ U) (eq : Q t = K p) :
    ∃ M : MonObj ((𝟙_ C) ⊞ U), M.one = biprod.inl ∧
      (biprod.inr ⊗ₘ biprod.inr) ≫ M.mul = p ≫ biprod.inl + t ≫ biprod.inr ∧
      IsConnectedEtaleAlgebraObject ℂ ((𝟙_ C) ⊞ U) := by
  obtain ⟨M, u, h, c⟩ := propositionA2_algebra fixed₀ fixed₁ p t eq
  let B := Mon.mk ((𝟙_ C) ⊞ U)
  let S : TwoSummandAlgebra.Splitting B U := ⟨Iso.refl _, (Category.comp_id _).trans u⟩
  have hp : S.cap = p := by
    change ((biprod.inr ≫ 𝟙 _) ⊗ₘ (biprod.inr ≫ 𝟙 _)) ≫ M.mul ≫ (𝟙 _ ≫ biprod.fst) = _
    rw [Category.comp_id, Category.id_comp, ← Category.assoc, h]
    simp
  let : Simple (RightModules.regular B.X) := simple_regular_of_cap S dim (hp ▸ nz)
  exact ⟨M, u, h, ⟨⟨⟨c⟩, Frobenius.separable_of_simple_regular ℂ B.X⟩,
    Frobenius.connected_of_simple_regular ℂ B.X⟩⟩

/-- The algebra part of Proposition A.2. The cap may be prescribed in
advance. Its normalization only uses that the unit channel is a line. -/
theorem propositionA2_iff [BraidedCategory C] [Simple U]
    (dim : 1 < fusionFPDim ℂ U) (line : Module.finrank ℂ (U ⊗ U ⟶ 𝟙_ C) = 1)
    (fixed₀ : ∀ f : U ⊗ U ⟶ 𝟙_ C, (β_ U U).hom ≫ f = f)
    (fixed₁ : ∀ f : U ⊗ U ⟶ U, (β_ U U).hom ≫ f = f)
    (p : U ⊗ U ⟶ 𝟙_ C) (nz : p ≠ 0) :
    (∃ B : Mon C, IsConnectedEtaleAlgebraObject ℂ B.X ∧ Nonempty (B.X ≅ (𝟙_ C) ⊞ U)) ↔
      ∃ t : U ⊗ U ⟶ U, Q t = K p := by
  constructor
  · rintro ⟨B, h, ⟨a⟩⟩
    obtain ⟨S⟩ := TwoSummandAlgebra.Splitting.exists_of_iso ℂ dim a
    obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one line
      (S.cap_ne_zero_of_separable ℂ dim h.1.2) p
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0 < 2)
    refine ⟨z • S.trivalent, ?_⟩
    have q : Q (z • S.trivalent) = z ^ 2 • Q S.trivalent := by
      simp only [Q, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, smul_sub, pow_two]
    rw [q, propositionA2_equation, hz, ← hs]
    simp only [K, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_sub]
  · rintro ⟨t, eq⟩
    obtain ⟨M, _, _, et⟩ := propositionA2_etale dim fixed₀ fixed₁ p nz t eq
    exact ⟨Mon.mk ((𝟙_ C) ⊞ U), et, ⟨Iso.refl _⟩⟩

end Sufficiency

end CatLib.MoritaClassification
