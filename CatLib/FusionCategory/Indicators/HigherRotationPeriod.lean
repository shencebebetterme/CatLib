module

public import CatLib.FusionCategory.Indicators.HigherCyclicRotation
public import CatLib.TensorCategory.Classification

/-! # The period of pivotal rotation

Concatenation of homogeneous tensor powers identifies all cuts of a cyclic
word with the same object. Rotating two consecutive blocks then rotates
their concatenation.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Concatenate right-associated powers, retaining the left recursion
of the tensor word. -/
def tensorPowerConcat (T : C) : (a b : ℕ) →
    tensorPowerObject T a ⊗ tensorPowerObject T b ≅ tensorPowerObject T (b+a)
  | 0, b => λ_ (tensorPowerObject T b)
  | a+1, b => (α_ T (tensorPowerObject T a) (tensorPowerObject T b)) ≪≫
      whiskerLeftIso T (tensorPowerConcat T a b)

private theorem power_cast_succ (T : C) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (tensorPowerObject T) (congrArg Nat.succ h)) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) h) := by subst b; simp [tensorPowerObject]

private theorem powerConcat_assoc (T : C) (a b c : ℕ) :
    (tensorPowerConcat T a b).hom ▷ tensorPowerObject T c ≫ (tensorPowerConcat T (b+a) c).hom =
      (α_ _ _ _).hom ≫ tensorPowerObject T a ◁ (tensorPowerConcat T b c).hom ≫
        (tensorPowerConcat T a (c+b)).hom ≫
          eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b a)) := by
  induction a with
  | zero =>
    simp only [Nat.add_zero, tensorPowerConcat, tensorPowerObject, eqToHom_refl, Category.comp_id]
    monoidal
  | succ a ih =>
    rw [show eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b (a+1))) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) (Nat.add_assoc c b a)) from
        power_cast_succ T (Nat.add_assoc c b a)]
    simp only [Nat.add_succ, tensorPowerConcat, Iso.trans_hom, whiskerLeftIso_hom, tensorPowerObject]
    calc
      _ = 𝟙 _ ⊗≫ T ◁ ((tensorPowerConcat T a b).hom ▷ tensorPowerObject T c ≫
          (tensorPowerConcat T (b+a) c).hom) := by monoidal
      _ = _ := by rw [ih]; monoidal

/-- The concatenation comparison with an explicitly specified total. -/
def powerCut (T : C) (a b n : ℕ) (h : b+a = n) :
    tensorPowerObject T a ⊗ tensorPowerObject T b ≅ tensorPowerObject T n :=
  tensorPowerConcat T a b ≪≫ eqToIso (congrArg (tensorPowerObject T) h)

/-- The two orders of concatenation agree after applying the associator. -/
theorem powerCut_assoc (T : C) (a b c ab bc n : ℕ)
    (hab : b+a = ab) (hbc : c+b = bc) (hl : c+ab = n) (hr : bc+a = n) :
    (powerCut T a b ab hab).hom ▷ tensorPowerObject T c ≫ (powerCut T ab c n hl).hom =
      (α_ _ _ _).hom ≫ tensorPowerObject T a ◁ (powerCut T b c bc hbc).hom ≫
        (powerCut T a bc n hr).hom := by
  subst ab; subst bc; subst n
  simpa [powerCut] using powerConcat_assoc T a b c

variable [RightRigidCategory C]

/-- Read a word of length n starting immediately after the first a
factors, with b factors remaining at the original cut. -/
def rotateBlock (p : PivotalStructure C) (T : C) (a b n : ℕ) (h : a+b = n)
    (f : 𝟙_ C ⟶ tensorPowerObject T n) : 𝟙_ C ⟶ tensorPowerObject T n :=
  rotateForm p (tensorPowerObject T a) (tensorPowerObject T b)
      (f ≫ (powerCut T a b n (by omega)).inv) ≫ (powerCut T b a n h).hom

/-- Moving consecutive blocks around the cut is the same operation as
moving their concatenation. -/
theorem rotateBlock_add (p : PivotalStructure C) (T : C) (a b c n : ℕ) (h : a+b+c = n)
    (f : 𝟙_ C ⟶ tensorPowerObject T n) :
    rotateBlock p T b (c+a) n (by omega) (rotateBlock p T a (b+c) n (by omega) f) =
      rotateBlock p T (a+b) c n h f := by
  let X := tensorPowerObject T a
  let Y := tensorPowerObject T b
  let Z := tensorPowerObject T c
  let xy := powerCut T a b (a+b) (by omega)
  let yz := powerCut T b c (b+c) (by omega)
  let zx := powerCut T c a (c+a) (by omega)
  let A := powerCut T a (b+c) n (by omega)
  let B := powerCut T (b+c) a n (by omega)
  let G := powerCut T b (c+a) n (by omega)
  let H := powerCut T (c+a) b n (by omega)
  let J := powerCut T (a+b) c n (by omega)
  let K := powerCut T c (a+b) n (by omega)
  have e₁ : xy.hom ▷ Z ≫ J.hom = (α_ X Y Z).hom ≫ X ◁ yz.hom ≫ A.hom :=
    powerCut_assoc T a b c _ _ n _ _ _ _
  have e₂ : yz.hom ▷ X ≫ B.hom = (α_ Y Z X).hom ≫ Y ◁ zx.hom ≫ G.hom :=
    powerCut_assoc T b c a _ _ n _ _ _ _
  have e₃ : zx.hom ▷ Y ≫ H.hom = (α_ Z X Y).hom ≫ Z ◁ xy.hom ≫ K.hom :=
    powerCut_assoc T c a b _ _ n _ _ _ _
  let F := f ≫ A.inv ≫ X ◁ yz.inv
  let r := rotateForm p X (Y ⊗ Z) F
  have first : rotateBlock p T a (b+c) n (by omega) f = r ≫ yz.hom ▷ X ≫ B.hom := by
    have nat := rotateForm_natural_rest p yz.hom F
    have cancel : F ≫ X ◁ yz.hom = f ≫ A.inv := by
      simp [F, ← whiskerLeft_comp]
      exact congrArg (f ≫ ·) (Category.comp_id A.inv)
    rw [cancel] at nat
    change rotateForm p X _ (f ≫ A.inv) ≫ B.hom = _
    rw [nat, Category.assoc]
  have second : rotateBlock p T a (b+c) n (by omega) f ≫ G.inv =
      (r ≫ (α_ Y Z X).hom) ≫ Y ◁ zx.hom := by
    apply (cancel_mono G.hom).mp
    simp [first, e₂]
  have last : (F ≫ (α_ X Y Z).inv) ≫ xy.hom ▷ Z = f ≫ J.inv := by
    apply (cancel_mono J.hom).mp
    simp [F, e₁]
  change rotateForm p Y _ (rotateBlock p T a (b+c) n _ f ≫ G.inv) ≫ H.hom =
    rotateForm p _ Z (f ≫ J.inv) ≫ K.hom
  rw [second, rotateForm_natural_rest, Category.assoc, e₃,
    ← Category.assoc (rotateForm p Y (Z ⊗ X) _), rotateForm_tensor,
    ← Category.assoc, ← rotateForm_natural_first, last]

omit [RightRigidCategory C] in
/-- Concatenating with the empty word is the right unitor. -/
theorem tensorPowerConcat_unit (T : C) (n : ℕ) :
    (tensorPowerConcat T n 0 ≪≫ eqToIso (congrArg (tensorPowerObject T) (Nat.zero_add n))).hom =
      (ρ_ (tensorPowerObject T n)).hom := by
  induction n with
  | zero => dsimp [tensorPowerConcat, tensorPowerObject]; monoidal
  | succ n ih =>
    change (tensorPowerConcat T (n+1) 0).hom ≫
      eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add (n+1))) = _
    rw [show eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add (n+1))) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add n)) from
        power_cast_succ T (Nat.zero_add n)]
    change (tensorPowerConcat T n 0).hom ≫ eqToHom (congrArg (tensorPowerObject T) (Nat.zero_add n)) = _ at ih
    simp only [tensorPowerConcat, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp]
    rw [ih]; dsimp only [tensorPowerObject]; monoidal

/-- Moving all the factors past the empty block fixes every invariant. -/
theorem rotateBlock_all (p : PivotalStructure C) (hp : p.iso.app (𝟙_ C) = FusionCenter.doubleDualUnit)
    (T : C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject T n) :
    rotateBlock p T n 0 n (by omega) f = f := by
  have h : powerCut T n 0 n (by omega) = ρ_ (tensorPowerObject T n) :=
    Iso.ext (tensorPowerConcat_unit T n)
  change rotateForm p (tensorPowerObject T n) (𝟙_ C) (f ≫ (powerCut T n 0 n _).inv) ≫
    (powerCut T 0 n n _).hom = _
  rw [h, rotateForm_to_unit p hp]
  change (f ≫ (λ_ _).inv) ≫ ((λ_ _).hom ≫ 𝟙 _) = f
  simp

/-- Rotate a homogeneous word by one factor.  Its length is positive. -/
def cyclicRotation (p : PivotalStructure C) (T : C) (m : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject T (m+1)) → (𝟙_ C ⟶ tensorPowerObject T (m+1)) :=
  rotateBlock p T 1 m (m+1) (by omega)

/-- The length of a homogeneous word is a period of its pivotal cyclic
rotation on the entire space of invariant tensors. -/
theorem cyclicRotation_period (p : PivotalStructure C)
    (hp : p.iso.app (𝟙_ C) = FusionCenter.doubleDualUnit) (T : C) (m : ℕ)
    (f : 𝟙_ C ⟶ tensorPowerObject T (m+1)) :
    (cyclicRotation p T m)^[m+1] f = f := by
  have accum (k : ℕ) (hk : k ≤ m) : (cyclicRotation p T m)^[k+1] f =
      rotateBlock p T (k+1) (m-k) (m+1) (by omega) f := by
    induction k with
    | zero => simp [cyclicRotation]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have step := rotateBlock_add p T (k+1) 1 (m-(k+1)) (m+1) (by omega) f
      simpa only [show 1+(m-(k+1)) = m-k by omega, show m-(k+1)+(k+1) = m by omega,
        cyclicRotation] using step
  simpa only [Nat.sub_self, rotateBlock_all p hp] using accum m le_rfl

end CatLib
