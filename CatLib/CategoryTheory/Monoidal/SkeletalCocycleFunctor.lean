module

public import CatLib.CategoryTheory.Monoidal.SkeletalCocycle
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Monoidal structures and their isomorphisms on skeletal cocycle categories

For a fixed degree homomorphism, the associativity square is exactly
EGNO (2.31), and the tensor square of an isomorphism is (2.33). We keep
the strong monoidal structures and natural isomorphisms themselves in
the equivalences below. No normalization assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.SkeletalCocycle
open CategoryTheory MonoidalCategory

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
    {ω : G → G → G → A} {η : H → H → H → A}
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G →* H)

local notation "F" => functor hω hη f
local notation "P" => (fun a b c => η (f a) (f b) (f c))
local notation "J" => {j : G → G → A // IsAssociatorGauge ω P j}

/-- EGNO (2.30). The unit comparison is forced to be `μ(1,1)⁻¹`. -/
def gaugeCoreMonoidal (j : J) : (F).CoreMonoidal where
  εIso := scalarIso (SkeletalCocycle.ext (map_one f).symm) (j.val 1 1)⁻¹
  μIso X Y := scalarIso (SkeletalCocycle.ext (map_mul f X.degree Y.degree).symm)
    (j.val X.degree Y.degree)
  μIso_hom_natural_left p X := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerRight, functor_map_scalar, scalarIso_hom, p.eq, mul_comm]
  μIso_hom_natural_right X p := by
    apply Hom.ext
    simp only [scalar_comp, scalar_whiskerLeft, functor_map_scalar, scalarIso_hom, p.eq, mul_comm]
  associativity X Y Z := by
    apply Hom.ext
    simpa [mul_assoc] using j.property.coherence X.degree Y.degree Z.degree
  left_unitality X := by
    apply Hom.ext
    simpa [mul_assoc] using j.property.left_unit X.degree
  right_unitality X := by
    apply Hom.ext
    simpa [mul_assoc] using j.property.right_unit X.degree

/-- Recover the comparison cochain from a strong monoidal structure. -/
def tensorator (m : (F).Monoidal) (a b : G) : A :=
  (m.toLaxMonoidal.μ ⟨a⟩ ⟨b⟩).scalar

/-- EGNO (2.31), with the pullback of the target associator. -/
theorem tensorator_gauge (m : (F).Monoidal) :
    IsAssociatorGauge ω P (tensorator hω hη f m) := by
  intro a b c
  let j := tensorator hω hη f m
  have eq := congrArg Hom.scalar (m.toLaxMonoidal.associativity ⟨a⟩ ⟨b⟩ ⟨c⟩)
  change j a b * (j (a*b) c * ω a b c) = η (f a) (f b) (f c) * (j b c * j a (b*c)) at eq
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq', ← eq]
  change ω a b c * (j (a*b) c * j a b) = _
  ac_rfl

/-- On these skeletal categories even the comparison at the unit is
determined by the tensorator. -/
theorem monoidal_ext (m n : (F).Monoidal)
    (h : ∀ X Y, m.toLaxMonoidal.μ X Y = n.toLaxMonoidal.μ X Y) : m = n := by
  apply Functor.Monoidal.toLaxMonoidal_injective
  apply Functor.LaxMonoidal.ext
  · have eq := congrArg Hom.scalar
      ((m.toLaxMonoidal.left_unitality ⟨1⟩).symm.trans (n.toLaxMonoidal.left_unitality ⟨1⟩))
    simp only [scalar_comp, scalar_whiskerRight, h] at eq
    exact Hom.ext (mul_right_cancel eq)
  · exact funext fun X => funext (h X)

/-- For a fixed map on degrees and the identity on coefficients, giving
a two-cochain solving (2.31) is equivalent to giving the full Mathlib
strong monoidal structure on the underlying functor. -/
def gaugeEquiv : J ≃ (F).Monoidal where
  toFun j := (gaugeCoreMonoidal hω hη f j).toMonoidal
  invFun m := ⟨tensorator hω hη f m, tensorator_gauge hω hη f m⟩
  left_inv _ := Subtype.ext rfl
  right_inv m := monoidal_ext hω hη f _ m (fun _ _ => Hom.ext rfl)

/-- A fixed degree map supports a monoidal structure precisely when
the source cocycle and pulled-back target cocycle are cohomologous. -/
theorem monoidal_iff : Nonempty (F).Monoidal ↔ AssociatorCohomologous ω P :=
  (gaugeEquiv hω hη f).symm.nonempty_congr.trans
    ⟨fun ⟨j⟩ => ⟨j.val, j.property⟩, fun ⟨j, h⟩ => ⟨⟨j, h⟩⟩⟩

/-- Allowing relabeling of degrees but keeping `A` fixed gives the
group-isomorphism form of EGNO 2.6.1(iii). -/
theorem equivalent_iff :
    (∃ E : SkeletalCocycle ω hω ≌ SkeletalCocycle η hη,
      FixesCoefficients E.functor ∧ Nonempty E.functor.Monoidal) ↔
    ∃ e : G ≃* H, AssociatorCohomologous ω (fun a b c => η (e a) (e b) (e c)) := by
  constructor
  · rintro ⟨E, hE, ⟨m⟩⟩
    let g := degreeHom E.functor
    have he : E.functor = functor hω hη g := eq_functor _ hE
    have bij := (isEquivalence_iff hω hη g).mp (he ▸ E.isEquivalence_functor)
    exact ⟨MulEquiv.ofBijective g bij, (monoidal_iff hω hη g).mp (he ▸ ⟨m⟩)⟩
  · rintro ⟨e, h⟩
    let g := e.toMonoidHom
    have := (isEquivalence_iff hω hη g).mpr e.bijective
    exact ⟨(functor hω hη g).asEquivalence, functor_fixesCoefficients g,
      (monoidal_iff hω hη g).mpr h⟩

/-- Monoidal natural isomorphisms between two specified structures on
the same functor. Pass the two lax structures separately so neither can
be inferred in place of the other. -/
abbrev MonoidalIso (m n : (F).Monoidal) :=
  {e : (F) ≅ (F) // @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
    m.toLaxMonoidal n.toLaxMonoidal}

/-- Since `A` is abelian, any choice of one scalar at each degree gives
a natural automorphism of the underlying functor. -/
def scalarNatIso (s : G → A) : (F) ≅ (F) :=
  NatIso.ofComponents (fun X => scalarIso rfl (s X.degree)) (by
    intro X Y p
    apply Hom.ext
    simp only [scalar_comp, functor_map_scalar, scalarIso_hom, p.eq, mul_comm])

/-- EGNO (2.32)–(2.33). Monoidal isomorphisms are exactly the one-cochains
whose coboundary is the ratio `j/l`. The tensor relation also implies the
unit square, including for non-normalized comparison maps. -/
def isoEquiv (j l : J) :
    MonoidalIso hω hη f (gaugeEquiv hω hη f j) (gaugeEquiv hω hη f l) ≃
      {s : G → A // ∀ a b, j.val a b * s (a*b) = l.val a b * (s b * s a)} where
  toFun t := ⟨fun a => (t.val.hom.app ⟨a⟩).scalar, by
    intro a b
    have eq := congrArg Hom.scalar (t.property.tensor ⟨a⟩ ⟨b⟩)
    let s (g : G) := (t.val.hom.app ⟨g⟩).scalar
    change j.val a b * s (a*b) = s a * s b * l.val a b at eq
    change j.val a b * s (a*b) = l.val a b * (s b * s a)
    rw [eq]
    ac_rfl⟩
  invFun s := ⟨scalarNatIso hω hη f s.val, by
    refine @isMonoidal_of_tensor _ _ _ _ _ _ _ _ (gaugeEquiv hω hη f j).toLaxMonoidal
      (gaugeEquiv hω hη f l) _ inferInstance ?_
    intro X Y
    apply Hom.ext
    change j.val X.degree Y.degree * s.val (X.degree * Y.degree) =
      s.val X.degree * s.val Y.degree * l.val X.degree Y.degree
    rw [s.property]
    ac_rfl⟩
  left_inv _ := by
    apply Subtype.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    exact Hom.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Isomorphism criterion for two fixed tensorators. -/
theorem nonempty_monoidalIso_iff (j l : J) :
    Nonempty (MonoidalIso hω hη f (gaugeEquiv hω hη f j) (gaugeEquiv hω hη f l)) ↔
      ∃ s : G → A, ∀ a b, j.val a b * s (a*b) = l.val a b * (s b * s a) :=
  (isoEquiv hω hη f j l).nonempty_congr.trans
    ⟨fun ⟨s⟩ => ⟨s.val, s.property⟩, fun ⟨s, h⟩ => ⟨⟨s, h⟩⟩⟩

end CatLib.SkeletalCocycle
