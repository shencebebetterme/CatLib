/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:15:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidLattice

/-! # Color-preserving braids on tensor words

For a family of objects with a biproduct, the actual tensor word of colors
`w` is a split summand in the tensor power of the biproduct. Braid generators
transport these summands by adjacent transpositions. The braid relations hold
in the ambient action, so the resulting blocks compose for matching colors.

The two generator formulas identify the blocks with the categorical braiding
and its right whiskerings. For a fixed coloring, the action on multiplicity
spaces intertwines with the action on a single repeated object. Thus the
monochromatic spectrum input suffices also for mixed words in §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory BraidedCategory Limits ArtinBraid

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {I : Type*} (F : I → C)

/-- The color in slot zero is the rightmost factor, matching the indexing
of adjacent crossings in `ArtinBraid`. -/
def word : {n : ℕ} → (Fin n → I) → C
  | 0, _ => 𝟙_ C
  | _+1, w => word (w ∘ Fin.succ) ⊗ F (w 0)

variable [HasZeroMorphisms C] [HasBiproduct F]

/-- The repeated-object tensor power containing every coloring. -/
abbrev ambient (n : ℕ) := InvolutiveCrossing.power (tensorRight (⨁ F)) (𝟙_ C) n

/-- Tensor the biproduct inclusions of the indicated colors. -/
def incl : {n : ℕ} → (w : Fin n → I) → (word F w ⟶ ambient F n)
  | 0, _ => 𝟙 _
  | _+1, w => incl (w ∘ Fin.succ) ⊗ₘ biproduct.ι F (w 0)

/-- Tensor the corresponding biproduct projections. -/
def proj : {n : ℕ} → (w : Fin n → I) → (ambient F n ⟶ word F w)
  | 0, _ => 𝟙 _
  | _+1, w => proj (w ∘ Fin.succ) ⊗ₘ biproduct.π F (w 0)

@[reassoc (attr := simp)]
theorem incl_proj {n : ℕ} (w : Fin n → I) : incl F w ≫ proj F w = 𝟙 _ := by
  induction n with
  | zero => simp [incl, proj]
  | succ n ih =>
    rw [incl, proj, tensorHom_comp_tensorHom, ih, biproduct.ι_π_self, id_tensorHom_id]
    rfl

/-- The idempotent selecting a given word in the ambient power. -/
def selector {n : ℕ} (w : Fin n → I) : ambient F n ⟶ ambient F n :=
  proj F w ≫ incl F w

theorem selector_succ {n : ℕ} (w : Fin (n+1) → I) :
    selector F w = selector F (w ∘ Fin.succ) ⊗ₘ
      (biproduct.π F (w 0) ≫ biproduct.ι F (w 0)) := by
  unfold selector
  rw [proj, incl, tensorHom_comp_tensorHom]

variable [BraidedCategory C]

omit [HasZeroMorphisms C] in
private theorem last_natural {X Y : C} (u : Y ⟶ Y) (f g : X ⟶ X) :
    (lastCrossing X Y).hom ≫ ((u ⊗ₘ f) ⊗ₘ g) =
      ((u ⊗ₘ g) ⊗ₘ f) ≫ (lastCrossing X Y).hom := by
  simp only [lastCrossing, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [associator_naturality_assoc, Category.assoc, Category.assoc,
    ← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_whiskerLeft_assoc, braiding_naturality]

local notation "sw" => AdjacentRelations.transposition

/-- A positive crossing exchanges exactly the two adjacent colors. -/
theorem crossing_selector {n : ℕ} (w : Fin n → I) (i : ℕ) (hi : i + 1 < n) :
    (crossing (⨁ F) (𝟙_ C) n i).hom ≫ selector F w =
      selector F (w ∘ sw n i) ≫ (crossing (⨁ F) (𝟙_ C) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have htail : (w ∘ sw (n+2) 0) ∘ Fin.succ ∘ Fin.succ =
            w ∘ Fin.succ ∘ Fin.succ := by
          funext a
          dsimp only [Function.comp_apply]
          rw [AdjacentRelations.transposition, dite_eq_left hi,
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        have h₀ : (w ∘ sw (n+2) 0) 0 = (w ∘ Fin.succ) 0 := by
          rw [Function.comp_apply, AdjacentRelations.transposition, dite_eq_left hi]
          change w (Equiv.swap 0 (Fin.succ 0) 0) = _
          rw [Equiv.swap_apply_left]
          rfl
        have h₁ : ((w ∘ sw (n+2) 0) ∘ Fin.succ) 0 = w 0 := by
          rw [Function.comp_apply, Function.comp_apply, AdjacentRelations.transposition, dite_eq_left hi]
          change w (Equiv.swap 0 (Fin.succ 0) (Fin.succ 0)) = _
          rw [Equiv.swap_apply_right]
        rw [crossing, selector_succ F w, selector_succ F (w ∘ sw (n+2) 0),
          selector_succ F (w ∘ Fin.succ), selector_succ F ((w ∘ sw (n+2) 0) ∘ Fin.succ),
          h₀, h₁, Function.comp_assoc, Function.comp_assoc, htail]
        exact last_natural _ _ _
    | succ i =>
      have hi' : i + 1 < n := by omega
      have htail : (w ∘ sw (n+1) (i+1)) ∘ Fin.succ = (w ∘ Fin.succ) ∘ sw n i := by
        funext a
        dsimp only [Function.comp_apply]
        rw [AdjacentRelations.transposition, dite_eq_left hi,
          AdjacentRelations.transposition, dite_eq_left hi', (Fin.succ_injective n).map_swap]
        rfl
      have h₀ : (w ∘ sw (n+1) (i+1)) 0 = w 0 := by
        rw [Function.comp_apply, AdjacentRelations.transposition, dite_eq_left hi,
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      rw [crossing, selector_succ F w, selector_succ F (w ∘ sw (n+1) (i+1)), htail, h₀]
      change _ ▷ _ ≫ _ = _ ≫ _ ▷ _
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, ih _ _ hi']

abbrev move {n : ℕ} (b : GroupOn n) := (action (⨁ F) (𝟙_ C) n b).asIso.hom

/-- Pull back a coloring of the output by the braid's endpoint permutation. -/
theorem move_selector {n : ℕ} (b : GroupOn n) (w : Fin n → I) :
    move F b ≫ selector F w = selector F (w ∘ endpointPerm n b) ≫ move F b := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]
    trivial
  induction hb using Subgroup.closure_induction generalizing w with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    unfold move
    rw [action_generator, endpointPerm, lift_generator]
    exact crossing_selector F w i (by omega)
  | one => simp [move]
  | mul a b _ _ ha hb =>
    unfold move at *
    rw [map_mul, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ha,
      ← Category.assoc, hb, Category.assoc]
    rfl
  | inv a _ ha =>
    unfold move at *
    apply (cancel_epi (action (⨁ F) (𝟙_ C) n a).asIso.hom).mp
    rw [map_inv, map_inv, Aut.inv_asIso, Iso.symm_hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp [Function.comp_def]

/-- The endpoint permutation preserves each color, including repeated colors. -/
def stabilizer {n : ℕ} (w : Fin n → I) : Subgroup (GroupOn n) where
  carrier := {b | w ∘ endpointPerm n b = w}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change w ∘ endpointPerm n a = w at ha
    change w ∘ endpointPerm n b = w at hb
    change w ∘ endpointPerm n (a * b) = w
    rw [map_mul]
    exact (congrArg (· ∘ endpointPerm n b) ha).trans hb
  inv_mem' := by
    intro a ha
    change w ∘ endpointPerm n a = w at ha
    change w ∘ endpointPerm n a⁻¹ = w
    rw [map_inv]
    simpa [Function.comp_def] using
      (congrArg (fun z : Fin n → I => z ∘ ((endpointPerm n a)⁻¹ : Equiv.Perm (Fin n))) ha).symm

variable {n : ℕ} (w : Fin n → I)

/-- Restrict the ambient morphism to the specified color summand. -/
def coloredMove (b : stabilizer w) : word F w ⟶ word F w :=
  incl F w ≫ move F b.val ≫ proj F w

@[reassoc]
theorem coloredMove_incl (b : stabilizer w) :
    coloredMove F w b ≫ incl F w = incl F w ≫ move F b.val := by
  have hw : w ∘ endpointPerm n b.val = w := b.property
  rw [coloredMove, Category.assoc, Category.assoc, ← selector, move_selector, hw, selector,
    Category.assoc (proj F w), incl_proj_assoc]

@[simp] theorem coloredMove_one : coloredMove F w 1 = 𝟙 _ := by
  simp [coloredMove, move]

theorem coloredMove_mul (a b : stabilizer w) :
    coloredMove F w (a * b) = coloredMove F w b ≫ coloredMove F w a := by
  conv_rhs => arg 2; unfold coloredMove
  rw [← Category.assoc, coloredMove_incl, Category.assoc]
  unfold coloredMove move
  rw [Subgroup.coe_mul, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]

/-- A matrix block of the Artin action, with potentially different input
and output colorings. -/
def block {m : ℕ} (u v : Fin m → I) (b : GroupOn m) : word F u ⟶ word F v :=
  incl F u ≫ move F b ≫ proj F v

/-- Blocks compose when the intermediate coloring matches. -/
theorem block_mul {m : ℕ} (u v z : Fin m → I) (a b : GroupOn m)
    (h : v ∘ endpointPerm m b = u) :
    block F u z (a * b) = block F u v b ≫ block F v z a := by
  unfold block
  rw [Category.assoc (incl F u), Category.assoc (move F b),
    ← Category.assoc (proj F v), ← selector, ← Category.assoc (move F b),
    move_selector, h, selector, Category.assoc, Category.assoc (proj F u), incl_proj_assoc]
  unfold move
  rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]

/-- Append a color on the right. -/
def append {m : ℕ} (u : Fin m → I) (a : I) : Fin (m+1) → I := Fin.cons a u

/-- At depth zero the block is the braiding of the two rightmost
colors, with associators for the prefix. -/
theorem block_zero (u : Fin n → I) (a b : I) :
    block F (append (append u a) b) (append (append u b) a) (generator (n+2) ⟨0, by omega⟩) =
      (α_ (word F u) (F a) (F b)).hom ≫ word F u ◁ (β_ (F a) (F b)).hom ≫
        (α_ (word F u) (F b) (F a)).inv := by
  change ((incl F u ⊗ₘ biproduct.ι F a) ⊗ₘ biproduct.ι F b) ≫
    move F (generator (n+2) ⟨0, by omega⟩) ≫ ((proj F u ⊗ₘ biproduct.π F b) ⊗ₘ biproduct.π F a) = _
  unfold move
  rw [action_generator]
  change _ ≫ (lastCrossing (⨁ F) (ambient F n)).hom ≫ _ = _
  simp only [lastCrossing, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_assoc,
    ← associator_inv_naturality, tensorHom_comp_whiskerLeft_assoc, braiding_naturality]
  simp only [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, incl_proj, Category.assoc, biproduct.ι_π_self,
    id_tensorHom, whiskerLeft_id, Category.comp_id]

/-- A crossing at positive depth is obtained by right whiskering. -/
theorem block_succ (u v : Fin n → I) (a : I) (i : Fin (n-1)) :
    block F (append u a) (append v a) (generator (n+1) ⟨i+1, by omega⟩) =
      block F u v (generator n i) ▷ F a := by
  change (incl F u ⊗ₘ biproduct.ι F a) ≫ move F (generator (n+1) ⟨i+1, by omega⟩) ≫
    (proj F v ⊗ₘ biproduct.π F a) = _
  unfold block move
  rw [action_generator, action_generator]
  change _ ≫ (crossing (⨁ F) (𝟙_ C) n i).hom ▷ _ ≫ _ = _
  rw [whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom, biproduct.ι_π_self, tensorHom_id]

/-- The block between matching colorings is an isomorphism. Its inverse
is the corresponding block of the inverse braid. -/
theorem block_isIso (u v : Fin n → I) (b : GroupOn n)
    (h : v ∘ endpointPerm n b = u) : IsIso (block F u v b) := by
  have h' : u ∘ endpointPerm n b⁻¹ = v := by
    rw [← h, map_inv]
    simp [Function.comp_def]
  refine ⟨⟨block F v u b⁻¹, ?_, ?_⟩⟩
  · rw [← block_mul F u v u b⁻¹ b h, inv_mul_cancel]
    simp [block, move]
  · rw [← block_mul F v u v b b⁻¹ h', mul_inv_cancel]
    simp [block, move]

theorem coloredMove_eq_block (b : stabilizer w) :
    coloredMove F w b = block F w w b.val := rfl

section Multiplicity
open NumberField

variable (k : Type*) [Field k] {D : Type*} [Category* D]
    [FusionCategory k D] [BraidedCategory D] (A : I → D) [HasBiproduct A] (S : D)

/-- Postcomposition on the multiplicity space of the colored word. -/
def multiplicityAction : stabilizer w →* Module.End k (S ⟶ word A w) where
  toFun b := Linear.rightComp k S (coloredMove A w b)
  map_one' := by
    rw [coloredMove_one]
    exact LinearMap.ext fun f => Category.comp_id f
  map_mul' a b := by
    rw [coloredMove_mul]
    exact LinearMap.ext fun f => (Category.assoc f _ _).symm

def inclusion : (S ⟶ word A w) →ₗ[k] (S ⟶ ambient A n) :=
  Linear.rightComp k S (incl A w)

omit [BraidedCategory D] in
theorem inclusion_injective : Function.Injective (inclusion w k A S) := by
  intro x y h
  change x ≫ incl A w = y ≫ incl A w at h
  simpa using congrArg (· ≫ proj A w) h

/-- The multiplicity inclusion intertwines every color-preserving braid. -/
theorem intertwine (b : stabilizer w) (x : S ⟶ word A w) :
    inclusion w k A S (multiplicityAction w k A S b x) =
      braidMultiplicityAction k (⨁ A) S n b.val (inclusion w k A S x) := by
  change (x ≫ coloredMove A w b) ≫ incl A w = (x ≫ incl A w) ≫ move A b.val
  rw [Category.assoc, coloredMove_incl, Category.assoc]

/-- Every eigenline of the colored action maps to an eigenline of the
ambient action with the same eigenvalue. -/
theorem eigenvalue_ambient (b : stabilizer w) {x : k}
    (hx : (multiplicityAction w k A S b).HasEigenvalue x) :
    (braidMultiplicityAction k (⨁ A) S n b.val).HasEigenvalue x := by
  obtain ⟨u, hu, hn⟩ := hx.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := inclusion w k A S u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun he =>
    hn (inclusion_injective w k A S (he.trans (map_zero _).symm))⟩
  rw [← intertwine, Module.End.mem_eigenspace_iff.mp hu, map_smul]

/-- Passing to mixed colors requires no stronger spectral hypothesis. -/
theorem eigenvalue_isIntegral (h : MonochromaticBraidSpectrum k D)
    [Simple S] (b : stabilizer w) {x : k}
    (hx : (multiplicityAction w k A S b).HasEigenvalue x) : IsIntegral ℤ x :=
  h (⨁ A) S n b.val x (eigenvalue_ambient w k A S b hx)

/-- The colored eigenvalues are algebraic units by the inverse braid. -/
theorem eigenvalue_isUnit (h : MonochromaticBraidSpectrum k D)
    [Simple S] (b : stabilizer w) {x : k}
    (hx : (multiplicityAction w k A S b).HasEigenvalue x) :
    IsUnit (⟨x, eigenvalue_isIntegral w k A S h b hx⟩ : integralClosure ℤ k) :=
  braid_eigenvalue_isUnit k h (⨁ A) S b.val (eigenvalue_ambient w k A S b hx)

theorem character_isIntegral [IsAlgClosed k] (h : MonochromaticBraidSpectrum k D)
    [Simple S] (b : stabilizer w) :
    IsIntegral ℤ (LinearMap.trace k _ (multiplicityAction w k A S b)) := by
  simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues
    (multiplicityAction w k A S b) (fun _ => eigenvalue_isIntegral w k A S h b) 1

/-- Integral form of an actual colored word, given its semisimple form
over the number field. The spectrum input uses only monochromatic powers. -/
theorem exists_integral_form [IsAlgClosed k] [Simple S] (h : MonochromaticBraidSpectrum k D)
    {K V : Type*} [Field K] [NumberField K] [Algebra K k]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (ρ : Representation K (stabilizer w) V) [ρ.IsSemisimpleRepresentation]
    (e : _root_.TensorProduct K k V ≃ₗ[k] (S ⟶ word A w))
    (he : ∀ b x, e ((ρ b).baseChange k x) = multiplicityAction w k A S b (e x)) :
    ∃ (L : Submodule (𝓞 K) V) (σ : Representation (𝓞 K) (stabilizer w) L)
      (u : _root_.TensorProduct (𝓞 K) K L ≃ₗ[K] V),
      Module.Finite (𝓞 K) L ∧ Module.Projective (𝓞 K) L ∧
      (∀ b (x : L), (σ b x : V) = ρ b x) ∧
      (∀ b x, u ((σ b).baseChange K x) = ρ b (u x)) := by
  refine exists_braid_integral_form ρ h (⨁ A) S (stabilizer w).subtype
    ((inclusion w k A S).comp e.toLinearMap)
    ((inclusion_injective w k A S).comp e.injective) ?_
  intro b x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
  exact intertwine w k A S b _

end Multiplicity

end CatLib.Frobenius.ColoredBraid
