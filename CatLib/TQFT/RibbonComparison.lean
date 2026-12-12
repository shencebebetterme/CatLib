module

public import CatLib.TQFT.ComparisonExt
public import CatLib.TQFT.GeneratorComparison
public import CatLib.TQFT.RibbonPresentation

/-!
# Comparison of ribbon diagram functors

For strong braided functors a comparison on signed boundaries is automatically
compatible with both crossings. For twist-preserving functors, one turn
suffices to control every integer framing. Hence only the original coupons
remain to be checked. See EGNO, *Tensor Categories*, §§8.1 and 8.10.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace CatLib.TQFT.Ribbons
open RibbonDiagram Presented
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*} {S : Planar.Rules (RibbonGenerator Q)}
    {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {F G : Ribbons S ⥤ C} [F.Braided] [G.Braided]
    (e : WireComparison F G)

theorem commutes_over (X Y : Word ι) : e.Commutes (over X Y) := by
  unfold WireComparison.Commutes
  let A : Ribbons S := ⟨X⟩
  let B : Ribbons S := ⟨Y⟩
  change F.map (β_ A B).hom ≫ _ = _ ≫ G.map (β_ A B).hom
  apply (cancel_epi (μ F A B)).mp
  rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc]
  erw [e.tensor Y X, ← Category.assoc, ← BraidedCategory.braiding_naturality,
    Category.assoc, ← Functor.LaxBraided.braided (F := G) A B, ← Category.assoc, ← e.tensor X Y,
    Category.assoc]

private theorem inverse {X Y : Word ι} (f : RibbonDiagram Q X Y) (g : RibbonDiagram Q Y X)
    (i : classOf S f ≫ classOf S g = 𝟙 _) (j : classOf S g ≫ classOf S f = 𝟙 _)
    (hf : e.Commutes f) : e.Commutes g := by
  change F.map (classOf S f) ≫ _ = _ ≫ G.map (classOf S f) at hf
  change F.map (classOf S g) ≫ _ = _ ≫ G.map (classOf S g)
  rw [← Category.comp_id (F.map (classOf S g) ≫ _), ← G.map_id, ← i, G.map_comp,
    Category.assoc, ← Category.assoc (e.wordIso.hom.app X), ← hf, Category.assoc,
    ← Category.assoc (F.map (classOf S g)), ← F.map_comp, j, F.map_id, Category.id_comp]

theorem commutes_under (X Y : Word ι) : e.Commutes (under X Y) :=
  inverse e (over Y X) (under X Y) (move S (.over_under Y X)) (move S (.under_over X Y))
    (commutes_over e Y X)

/-- A single commutative square for the twist implies all the squares
for signed powers `θ^m`. -/
theorem commutes_twist (X : Word ι) (h : e.Commutes (twist X 1)) (m : ℤ) :
    e.Commutes (twist X m) := by
  have transport {f g : RibbonDiagram Q X X} (eq : classOf S f = classOf S g)
      (hg : e.Commutes g) : e.Commutes f := by
    unfold WireComparison.Commutes at *
    unfold classOf at eq
    rw [eq]
    exact hg
  have pos (n : ℕ) : e.Commutes (twist X n) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      refine transport (move S (.twist_zero X)) ?_
      change F.map (𝟙 (⟨X⟩ : Ribbons S)) ≫ _ = _ ≫ G.map (𝟙 (⟨X⟩ : Ribbons S))
      erw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact transport (move S (.twist_add X n 1)) (e.seq ih h)
  cases m with
  | ofNat n => exact pos n
  | negSucc n =>
    let t := ((n + 1 : ℕ) : ℤ)
    exact inverse e (twist X t) (twist X (-t)) (twist_inverse S X t)
      (by have w := twist_inverse S X (-t); rw [neg_neg] at w; exact w) (pos (n+1))

variable (e : BoundaryComparison F G) [RigidCategory C] (r : RibbonStructure C)
    (hF : ∀ X, F.map ((ribbon S).θ.hom.app X) = r.θ.hom.app (F.obj X))
    (hG : ∀ X, G.map ((ribbon S).θ.hom.app X) = r.θ.hom.app (G.obj X))
    (q : ∀ {X Y} (c : Q X Y), e.Commutes (RibbonDiagram.coupon c))

include hF hG q in
/-- Two twist-preserving braided functors agreeing on the signed boundaries
and the original coupons have a unique monoidal comparison over those data. -/
theorem comparison_unique :
    ∃! i : F ≅ G, i.hom.IsMonoidal ∧ ∀ X : Word ι,
      i.hom.app ⟨X⟩ = e.wordIso.hom.app X := by
  apply e.existsUnique
  intro X Y c
  cases c with
  | coupon c => exact q c
  | over X Y => exact commutes_over e.toWireComparison X Y
  | under X Y => exact commutes_under e.toWireComparison X Y
  | twist X m =>
    apply commutes_twist e.toWireComparison X _ m
    let A : Ribbons S := ⟨X⟩
    change F.map ((ribbon S).θ.hom.app A) ≫ _ = _ ≫ G.map ((ribbon S).θ.hom.app A)
    rw [hF, hG]
    exact (r.θ.hom.naturality (e.wordIso.hom.app X)).symm

include hF hG q in
/-- Once a compatible boundary comparison is given, its extension is unique
even among monoidal isomorphisms prescribed only on the colors `up a`. -/
theorem comparison_unique_on_colors :
    ∃! i : F ≅ G, i.hom.IsMonoidal ∧ ∀ a : ι,
      i.hom.app ⟨.of (.up a)⟩ = e.wordIso.hom.app (.of (.up a)) := by
  obtain ⟨j, ⟨hj, hj'⟩, _⟩ := comparison_unique e r hF hG q
  refine ⟨j, ⟨hj, fun a => hj' _⟩, ?_⟩
  rintro i ⟨hi, hi'⟩
  exact monoidalIso_ext i j (fun a => (hi' a).trans (hj' _).symm)

end CatLib.TQFT.Ribbons
