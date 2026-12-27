/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:05:00 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Tensor
public import CatLib.CategoryTheory.Semisimple.SimpleRepresentatives
public import CatLib.CategoryTheory.Semisimple.AdditiveExtension

/-!
# Specializing natural isomorphisms

Apply a point of the coefficient ring to natural isomorphisms between
scalar-extended additive functors. It suffices to specialize the two
directions on simple representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension.Specializes
open CategoryTheory MonoidalCategory Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K L C D : Type*} [Field K] [Field L] [Algebra K L]
    [Category* C] [Preadditive C] [Category* D] [Preadditive D] [Linear K D]
    {A : Subalgebra K L} {φ : A →ₐ[K] K} {X Y : D}

local notation "J" => of K L D

theorem sum {ι : Type*} (I : Finset ι)
    {f : ι → ((J).obj X ⟶ (J).obj Y)} {g : ι → (X ⟶ Y)}
    (h : ∀ i, Specializes φ (f i) (g i)) :
    Specializes φ (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [Functor.map_zero] using constant φ (0 : X ⟶ Y)
  | @insert i I ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h i).add ih

variable [HasSimpleBiproducts C]

theorem of_simple (F G : C ⥤ D) [F.Additive] (t : F ⋙ J ⟶ G ⋙ J)
    (s : ∀ i : SimpleClass C, ∃ u : F.obj i.rep ⟶ G.obj i.rep, Specializes φ (t.app i.rep) u)
    (V : C) : ∃ u : F.obj V ⟶ G.obj V, Specializes φ (t.app V) u := by
  obtain ⟨d⟩ := SimpleClass.nonempty_decomposition V
  choose u hu using s
  have h (i : Fin d.n) := (constant φ (F.map (d.π i))).comp
    ((hu (d.idx i)).comp (constant φ (G.map (d.ι i))))
  have q := sum Finset.univ h
  have eq : t.app V = ∑ i, (F ⋙ J).map (d.π i) ≫ t.app (d.idx i).rep ≫ (G ⋙ J).map (d.ι i) := by
    conv_lhs => rw [← Category.id_comp (t.app V), ← d.sum_map_π_comp_map_ι (F ⋙ J)]
    simp only [Preadditive.sum_comp, Category.assoc, t.naturality]
  rw [eq]
  exact ⟨_,q⟩

/-- The point applies to both directions of the isomorphism. -/
def CanSpecialize (φ : A →ₐ[K] K) (e : (J).obj X ≅ (J).obj Y) : Prop :=
  (∃ u : X ⟶ Y, Specializes φ e.hom u) ∧ (∃ v : Y ⟶ X, Specializes φ e.inv v)

theorem CanSpecialize.iso {e : (J).obj X ≅ (J).obj Y} (h : CanSpecialize φ e) :
    ∃ a : X ≅ Y, Specializes φ e.hom a.hom := by
  obtain ⟨⟨u,f⟩,⟨v,g⟩⟩ := h
  exact ⟨⟨u,v,(f.comp g).eq (.constant φ _) (e.hom_inv_id.trans ((J).map_id _).symm),
    (g.comp f).eq (.constant φ _) (e.inv_hom_id.trans ((J).map_id _).symm)⟩,f⟩

theorem eventually_iso (e : (J).obj X ≅ (J).obj Y) :
    ∀ᶠ s : Finset L in atTop, ∀ φ : (Algebra.adjoin K (s : Set L)) →ₐ[K] K,
      CanSpecialize φ e := by
  filter_upwards [eventually e.hom, eventually e.inv] with s h g φ
  exact ⟨h φ,g φ⟩

theorem CanSpecialize.of_simple (F G : C ⥤ D) [F.Additive] [G.Additive]
    (e : ∀ V, (J).obj (F.obj V) ≅ (J).obj (G.obj V))
    (nat : ∀ {V W} (f : V ⟶ W), (J).map (F.map f) ≫ (e W).hom = (e V).hom ≫ (J).map (G.map f))
    (s : ∀ i : SimpleClass C, CanSpecialize φ (e i.rep)) (V : C) :
    CanSpecialize φ (e V) := by
  let t : F ⋙ J ≅ G ⋙ J := NatIso.ofComponents e (fun f => nat f)
  exact ⟨Specializes.of_simple F G t.hom (fun i => (s i).1) V,
    Specializes.of_simple G F t.inv (fun i => (s i).2) V⟩

end CatLib.ScalarExtension.Specializes
