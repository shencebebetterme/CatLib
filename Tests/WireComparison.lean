import CatLib.TQFT.WireComparison

/-! # Signed-letter comparisons in a planar presentation -/

noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal CatLib CatLib.TQFT CatLib.TQFT.Presented

universe u v w t
variable {ι : Type u} {Q : Word ι → Word ι → Type v} {R : Planar.Rules Q}
    {C : Type t} [Category.{w} C] [MonoidalCategory C]
    (F G : Presented R ⥤ C) [F.Monoidal] [G.Monoidal]
    (u : ∀ s : Strand ι, F.obj ⟨.of s⟩ ≅ G.obj ⟨.of s⟩)

example : (wires R).Monoidal := inferInstance

example : (wireIso F G u).hom.IsMonoidal := inferInstance

example (s : Strand ι) : (wireIso F G u).hom.app (.of s) = (u s).hom :=
  wireIso_of F G u s

example : ε F ≫ (wireIso F G u).hom.app (𝟙_ (Word ι)) = ε G :=
  wireIso_unit F G u

example (s t : Strand ι) :
    μ F ⟨.of s⟩ ⟨.of t⟩ ≫
      (wireIso F G u).hom.app (FreeMonoidalCategory.of s ⊗ .of t) =
      ((u s).hom ⊗ₘ (u t).hom) ≫ μ G ⟨.of s⟩ ⟨.of t⟩ :=
  wireIso_tensor F G u (.of s) (.of t)

-- A rebracketing may involve unitors, inverse associators and tensor products.
example {X Y : Word ι} (h : TensorWord.leaves X = TensorWord.leaves Y) :
    F.map ((wires R).map (TensorWord.rebracket h).hom) ≫ (wireIso F G u).hom.app Y =
      (wireIso F G u).hom.app X ≫ G.map ((wires R).map (TensorWord.rebracket h).hom) :=
  (wireIso F G u).hom.naturality _

example : wireIso F F (fun _ => Iso.refl _) = Iso.refl (wires R ⋙ F) := by
  have : (Iso.refl (wires R ⋙ F)).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (wires R ⋙ F)))
  exact (wireIso_unique F F (fun _ => Iso.refl _) (Iso.refl _) (fun _ => rfl)).symm

#print axioms CatLib.TensorWord.isoAt_natural
#print axioms CatLib.TensorWord.extendIso_isMonoidal
#print axioms CatLib.TensorWord.extendIso_unique
#print axioms CatLib.TQFT.Presented.wiresMonoidal
#print axioms CatLib.TQFT.Presented.wireIso_isMonoidal
#print axioms CatLib.TQFT.Presented.wireIso_of
#print axioms CatLib.TQFT.Presented.wireIso_unit
#print axioms CatLib.TQFT.Presented.wireIso_tensor
#print axioms CatLib.TQFT.Presented.wireIso_unique
