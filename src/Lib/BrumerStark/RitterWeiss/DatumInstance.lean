module

public import Lib.BrumerStark.RitterWeiss.ExtensionClass
public import Lib.BrumerStark.RitterWeiss.TransposeDuality

/-!
# Assembly of `RitterWeissDatum` and Proof of `RitterWeissProp`

Combines:
- `RichData.exists_richDiagram` (fundamental exact sequence, DK eq. (148)),
- `MinusPresentation.minusQuadraticPresentation` (quadratic presentation over `ℤ_ℓ[G]⁻`, DK Lemma A.5),
- `TransposeDuality.nonempty_transposeEquiv` (transpose duality, DK Cor. 6.2 & Lemma A.8), and
- `ExtensionClass.ritterWeiss_extensionClass` (extension-class property, DK Lemma 6.4)
to prove `theorem ritterWeiss : RitterWeissProp`.
-/

@[expose] public section

noncomputable section

open CategoryTheory NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

/-- Assemble `RitterWeissDatum ℓ F H D Sram` from a `RichDiagram F H Sram D.T`. -/
def ritterWeissDatumOfRichDiagram {ℓ : ℕ} [Fact ℓ.Prime]
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] {C : PlaceChoice F H}
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram) (rd : RichDiagram F H Sram D.T C) :
    RitterWeissDatum ℓ F H D Sram where
  Nabla := rd.rw.nabla.ρ.asModule
  finite := by
    have : Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Bθ.ρ.asModule :=
      Module.Finite.of_basis rd.basisBθ
    exact Module.Finite.of_surjective (bToNablaLin F H rd) (surjective_bToNablaLin F H rd)
  incl := (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.clToNabla).hom
  proj := (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.nablaToX).hom
  incl_injective := (Rep.mono_iff_injective rd.rw.clToNabla).1 rd.rw.p1_shortExact.mono_f
  proj_surjective := (Rep.epi_iff_surjective rd.rw.nablaToX).1 rd.rw.p1_shortExact.epi_g
  exact := (Rep.exact_iff_function_exact _).1 rd.rw.p1_shortExact.exact
  presentation := minusQuadraticPresentation ℓ F H D Sram hSram rd
  transposeEquiv := Classical.choice (nonempty_transposeEquiv ℓ F H D Sram hSram rd)
  extensionClass := fun B₀ Bp B₁ _ _ _ _ _ _ ι π hι hπ hιπ α γ L _ _ _ _ _ _ κ hκ_coc hκ_frob
      hκ_loc ↦
    ritterWeiss_extensionClass ℓ F H D Sram rd B₀ Bp B₁ ι π hι hπ hιπ α γ L κ hκ_coc hκ_frob
      hκ_loc

/-- **Frozen Contract `#3` (`RitterWeissProp`)**: for every odd prime `ℓ`, totally real field `F`,
CM abelian Galois extension `H / F`, `DKSData ℓ F H`, and ramified prime set `Sram`, there exists
a `RitterWeissDatum ℓ F H D Sram` satisfying DK `(P1)`–`(P4)`. -/
theorem ritterWeiss : RitterWeissProp := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ D Sram hSram
  have hdisj : Disjoint Sram D.T :=
    Finset.disjoint_left.2 fun v hvS hvT ↦
      (hSram v).1 hvS (D.hram v (D.hT_ℓ v hvT))
  have hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ Sram →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := by
    intro v hv
    by_contra hnot
    exact hv ((hSram v).2 hnot)
  obtain ⟨C⟩ := exists_placeChoice F H
  obtain ⟨rd⟩ := exists_richDiagram F H Sram D.T hdisj hS_ram C
  exact ⟨ritterWeissDatumOfRichDiagram D Sram hSram rd⟩

end Lib.BrumerStark.RitterWeiss
