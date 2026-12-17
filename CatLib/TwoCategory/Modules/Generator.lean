/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:20:33 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.TwoCategory.Generator

/-! # Condensing the regular module

If the image of a left adjoint contains a separator, its counit is
pointwise epic. Apply this to a module functor out of the regular
module that takes `𝟙_ C` to a projective separator. Local semisimplicity
then splits the counit by a module natural transformation, producing
a 2-condensation. For fusion `C` this also proves connectedness.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant
for 4-manifolds*, §§1.3–1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits MonoidalCategory
universe v u w t

section
variable {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {G : B ⥤ A}

/-- If the image of `F` contains a separator `P`, then every component
`a.counit.app Y` is epic. Indeed, each map `P ⟶ Y` factors through the
counit via the adjunction. -/
theorem epi_counit_of_separator (a : F ⊣ G) {P : B} (h : IsSeparator P)
    {X : A} (i : F.obj X ≅ P) (Y : B) : Epi (a.counit.app Y) where
  left_cancellation f g eq := by
    apply h.def
    intro t
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc, ← Category.assoc]
    have fac := (a.homEquiv X Y).symm_apply_apply (i.hom ≫ t)
    rw [Adjunction.homEquiv_counit] at fac
    rw [← fac, Category.assoc, Category.assoc, eq]

end

private theorem singleton_isEquivalence {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.IsEquivalence] :
    (Functor.pi' (C := fun _ : Fin 1 => B) (fun _ => F)).IsEquivalence where
  faithful := ⟨fun h => F.map_injective (congrFun h 0)⟩
  full := ⟨fun {X Y} η => by
    refine ⟨F.preimage (η 0), ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact F.map_preimage (η 0)⟩
  essSurj := ⟨fun Y => by
    refine ⟨F.objPreimage (Y 0), ⟨Pi.isoMk (fun i => ?_)⟩⟩
    rw [Subsingleton.elim i 0]
    exact F.objObjPreimageIso (Y 0)⟩

/-- Any object `X` is the direct sum of one copy of itself, using
`𝟙 X` for both the inclusion and projection. -/
def DirectSum.singleton {B : Type*} [Bicategory B] (X : B) :
    DirectSum (fun _ : Fin 1 => X) X where
  π _ := 𝟙 X
  ι₀ _ := 𝟙 X
  diagonal _ := Bicategory.leftUnitor _
  offDiagonal i j h := (h (Subsingleton.elim i j)).elim
  universal Z := by
    let : (Bicategory.postcomp Z (𝟙 X)).IsEquivalence :=
      Functor.isEquivalence_of_iso (Bicategory.rightUnitorNatIso Z X).symm
    exact singleton_isEquivalence (Bicategory.postcomp Z (𝟙 X))
  couniversal Z := by
    let : (Bicategory.precomp Z (𝟙 X)).IsEquivalence :=
      Functor.isEquivalence_of_iso (Bicategory.leftUnitorNatIso X Z).symm
    exact singleton_isEquivalence (Bicategory.precomp Z (𝟙 X))

namespace ModCat
section
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] {M N : ModCat.{v,u} k C}

/-- The module counit `(adjunction d).counit` is epic as a 2-cell if
`F.obj.toFunctor` reaches a separator. -/
theorem epi_counit {F : M ⟶ N} {G : N ⟶ M} (d : RightExactModuleFunctor.AdjunctionData F G)
    {P : N} (h : IsSeparator P) {X : M} (i : F.obj.toFunctor.obj X ≅ P) :
    Epi (adjunction (F := F) (G := G) d).counit where
  left_cancellation η θ eq := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext Y
    let := epi_counit_of_separator d.adj h i Y
    exact (cancel_epi (d.adj.counit.app Y)).mp congr($(eq).hom.hom.app Y)

end

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

section
variable (C : Type u) [Category.{v} C] [MultifusionCategory k C]

/-- Every object `M` admits a 2-condensation from `regular k C`.
Choose `F` with `F(𝟙_ C)` a separator and split its counit. -/
theorem regular_condenses (M : ModCat.{v,u} k C) :
    Nonempty (Condensation (regular k C) M) := by
  obtain ⟨P, _, h⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let F := (regularHom M).inverse.obj P
  let d := RightExactModuleFunctor.rightAdjointData F M.exactAction
  let G : M ⟶ regular k C := d.1
  let a := adjunction (F := F) (G := G) d.2
  let : Epi a.counit := epi_counit (F := F) (G := G) d.2 h
    (X := 𝟙_ C) ((regularHom M).counitIso.app P)
  let := projective_of_semisimple
    (fun f : M ⟶ M => LocallyFiniteSemisimple.semisimple (k := k) f) (𝟙 M)
  exact ⟨⟨F, G, ⟨Projective.factorThru (𝟙 _) a.counit, a.counit, Projective.factorThru_comp _ _⟩⟩⟩

/-- One copy of `regular k C` suffices to generate every module by
2-condensation. -/
theorem regular_generates : Generates (regular k C) :=
  fun M => ⟨1, _, ⟨DirectSum.singleton _⟩, regular_condenses k C M⟩

/-- The regular object is linked to every simple module category. -/
theorem linked_regular (M : ModCat.{v,u} k C) [SimpleObject M] :
    Linked (regular k C) M := by
  obtain ⟨c⟩ := regular_condenses k C M
  refine ⟨c.f, fun h => Simple.not_isZero (𝟙 M) ?_⟩
  have z := (Bicategory.precomp M c.g).map_isZero h
  exact IsZero.of_epi c.retraction.r z

end

/-- For fusion `C`, any two simple module categories are linked by a
nonzero module functor, via the simple regular object. -/
theorem connected (C : Type u) [Category.{v} C] [FusionCategory k C] :
    Connected (ModCat.{v,u} k C) := by
  intro M N hM hN
  let : SimpleObject (regular k C) := (simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)
  exact Linked.trans k (linked_regular k C M).symm (linked_regular k C N)

end ModCat
end CatLib.TwoCategory
