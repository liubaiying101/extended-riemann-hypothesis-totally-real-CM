module

public import Lib.HilbertModularForms.Geometry.RMModuli.OpenAbelianLocus
public import Lib.Shimura.ThetaModuli.FamilyFromPoints

/-!
# CM-Free Algebraic Extension of RM Group Law & `𝓞_F`-Action (`U_ab → AbelianScheme`)

Adapts `New.Variety.exists_isRegularOn_riemann_coefficient`, `exists_maps_of_riemann_relation`,
and `New.exists_isAbelianScheme` cleanly to any totally real field `F` and arbitrary commutative
group of theta indices `T` (zero `CMBase`, zero `PEL`), and packages the bridge from
`New.IsAbelianScheme` + `New.ModuleObj (𝓞 F)` to `TauCeti.AlgebraicGeometry.AbelianScheme` +
`RMModuli.RMAction`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.PointFn
  New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- CM-free nonvanishing-index condition at a scheme point `t : S` for a family of coordinate
line bundles `c : L → LineBundle S T` and an inclusion `ι : T → L`. -/
def RMIsNonvanishingIndex {S : Scheme.{0}} {L T : Type} [AddCommGroup T]
    (ι : T → L) (c : L → LineBundle S T) (t : S) (a : T) : Prop :=
  ∀ l k : T, l + k = a → t ∈ (c (ι l)).opens k

theorem rmIsNonvanishingIndex_of_mem_peakChartsOpen {S : Scheme.{0}} {L T : Type}
    [AddCommGroup T] [Fintype T] (ι : T → L) (c : L → LineBundle S T) {t : S}
    (ht : t ∈ peakChartsOpen ι c) (s : T) :
    ∃ o : T, RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
      RMIsNonvanishingIndex ι c t (s - o) := by
  obtain ⟨o, ho⟩ := (mem_peakChartsOpen_iff ι c t).1 ht s
  exact ⟨o, fun l k h ↦ ho l k (Or.inl h), fun l k h ↦ ho l k (Or.inr (Or.inl h)),
    fun l k h ↦ ho l k (Or.inr (Or.inr h))⟩

theorem exists_isRegularOn_rmRiemann_coeff {S : Scheme.{0}} {L T K κ : Type}
    [AddCommGroup T] [Fintype T] [Fintype K] {ι : T → L} {c : L → LineBundle S T}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R) (hT : IsUnit (Fintype.card T : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {θ0 : κ → T → ℂ}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i) (θ0 i))
    (h_index : ∀ (t : S) (s : T), ∃ o : T,
      RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
        RMIsNonvanishingIndex ι c t (s - o))
    {V : Type} (prod1 prod2 : κ → ((Bool ⊕ K) ⊕ (Bool ⊕ K) → T) → V → V → ℂ)
    (coeffN : ℕ) (shift : T → T → (Bool ⊕ K) ⊕ (Bool ⊕ K) → T)
    (sumIdx : ((Bool ⊕ K) ⊕ (Bool ⊕ K) → T) → T)
    (hrel : ∀ (i : κ) (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → T) (o : T) (y z : V),
      (Fintype.card T : ℂ) * (θ0 i o * θ0 i (sumIdx μ - o)) * prod1 i μ y z =
        (coeffN : ℂ) * (θ0 i (μ (.inl (.inl true))) * θ0 i (μ (.inl (.inl false)))) *
          ∑ s : T, prod2 i (shift o s) y z)
    (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → T) (t : S) :
    ∃ U : S.Opens, t ∈ U ∧ ∃ (μ' : T → (Bool ⊕ K) ⊕ (Bool ⊕ K) → T) (r : PointFn S),
      IsRegularOn r U ∧ ∀ (i : κ) (y z : V), LandsIn (η i) U →
        r (.of ℂ) (η i) * ∑ s : T, prod2 i (μ' s) y z = prod1 i μ y z := by
  obtain ⟨o, ho, -, ho_sub⟩ := h_index t (sumIdx μ)
  let τ : Γ(S, ⊤) :=
    (coeffN : Γ(S, ⊤)) * ↑(hT.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹
  let U : S.Opens := (c (ι 0)).opens o ⊓ (c (ι 0)).opens (sumIdx μ - o)
  let r : PointFn S :=
    ofSection τ * (c (ι 0)).transition o (μ (.inl (.inl true))) *
      (c (ι 0)).transition (sumIdx μ - o) (μ (.inl (.inl false)))
  have hr : IsRegularOn r U :=
    (((isRegularOn_ofSection τ).mul
      ((hc (ι 0)).isRegularOn_transition o (μ (.inl (.inl true))))).mul
      ((hc (ι 0)).isRegularOn_transition (sumIdx μ - o) (μ (.inl (.inl false))))).mono
      (le_inf (le_inf le_top inf_le_left) inf_le_right)
  have ht_mem : t ∈ U := ⟨ho 0 o (zero_add o), ho_sub 0 (sumIdx μ - o) (zero_add _)⟩
  refine ⟨U, ht_mem, shift o, r, hr, fun i y z hi ↦ ?_⟩
  obtain ⟨hi1, hi2⟩ := landsIn_inf.1 hi
  have ho_u : IsUnit (θ0 i o) := ((hx0 i).landsIn_iff_isUnit o).1 hi1
  have hsub_u : IsUnit (θ0 i (sumIdx μ - o)) := ((hx0 i).landsIn_iff_isUnit (sumIdx μ - o)).1 hi2
  have hT_u : IsUnit (Fintype.card T : ℂ) := by
    have hcard := (hT.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).map
      (evalSection (η i) landsIn_top).hom
    simpa only [map_natCast] using hcard
  have h_tau : (Fintype.card T : ℂ) * ofSection τ (.of ℂ) (η i) = (coeffN : ℂ) := by
    rw [ofSection_eq landsIn_top, map_mul, map_natCast, mul_left_comm]
    have hinv : (Fintype.card T : ℂ) *
        (evalSection (η i) landsIn_top) ↑(hT.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹ =
        1 := by
      rw [← map_natCast (evalSection (η i) landsIn_top).hom,
        ← map_natCast ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom, ← map_mul,
        (hT.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).mul_val_inv, map_one]
    rw [hinv, mul_one]
  have h1 := (hx0 i).transition_mul_eq ho_u (μ (.inl (.inl true)))
  have h2 := (hx0 i).transition_mul_eq hsub_u (μ (.inl (.inl false)))
  have h_nz : (Fintype.card T : ℂ) * (θ0 i o * θ0 i (sumIdx μ - o)) ≠ 0 :=
    mul_ne_zero hT_u.ne_zero (mul_ne_zero ho_u.ne_zero hsub_u.ne_zero)
  apply mul_left_cancel₀ h_nz
  calc
    (Fintype.card T : ℂ) * (θ0 i o * θ0 i (sumIdx μ - o)) *
        (r (.of ℂ) (η i) * ∑ s : T, prod2 i (shift o s) y z)
      = ((Fintype.card T : ℂ) * ofSection τ (.of ℂ) (η i)) *
          ((c (ι 0)).transition o (μ (.inl (.inl true))) (.of ℂ) (η i) * θ0 i o *
            ((c (ι 0)).transition (sumIdx μ - o) (μ (.inl (.inl false))) (.of ℂ) (η i) *
              θ0 i (sumIdx μ - o))) *
          ∑ s : T, prod2 i (shift o s) y z := by
        dsimp only [r, Pi.mul_apply]
        ring
    _ = (coeffN : ℂ) * (θ0 i (μ (.inl (.inl true))) * θ0 i (μ (.inl (.inl false)))) *
          ∑ s : T, prod2 i (shift o s) y z := by
        rw [h_tau, h1, h2]
    _ = (Fintype.card T : ℂ) * (θ0 i o * θ0 i (sumIdx μ - o)) * prod1 i μ y z :=
        (hrel i μ o y z).symm

theorem exists_maps_of_rmLocalCombination {S : Scheme.{0}} {V T κ I : Type}
    [Fintype T] [Fintype I] {η : κ → (Spec (.of ℂ) ⟶ S)}
    {A : Over S} {N : LineBundle A.left T} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    {θ : κ → T → V → ℂ}
    (he_θ : ∀ (i : κ) (z : V), N.IsHomogeneousCoords (e i z).left (fun k : T ↦ θ i k z))
    (he_pairs : IsSeparatingFamily fun s : (κ × V) × V ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {comb1 comb2 : κ → I → V → V → V}
    (ψ : I → (A ⊗ A ⟶ A))
    (hψ : ∀ (l : I) (i : κ) (y z : V), lift (e i z) (e i y) ≫ ψ l = e i (comb2 i l z y))
    {Q : Type} [Fintype Q]
    (h12 : IsLocalCombination Q (fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
      (fun s (μ : I → T) ↦ ∏ l : I, θ s.1.1 (μ l) (comb1 s.1.1 l s.2 s.1.2))
      (fun s (μ : I → T) ↦ ∏ l : I, θ s.1.1 (μ l) (comb2 s.1.1 l s.2 s.1.2)))
    (h21 : IsLocalCombination Q (fun s : (κ × V) × V ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
      (fun s (μ : I → T) ↦ ∏ l : I, θ s.1.1 (μ l) (comb2 s.1.1 l s.2 s.1.2))
      (fun s (μ : I → T) ↦ ∏ l : I, θ s.1.1 (μ l) (comb1 s.1.1 l s.2 s.1.2))) :
    ∃ G : I → (A ⊗ A ⟶ A),
      ∀ (l : I) (i : κ) (y z : V), lift (e i z) (e i y) ≫ G l = e i (comb1 i l z y) := by
  classical
  have h_proper : IsProper A.hom := hN.isProper
  have h_bin {X Y : Over S} (hX : IsProper X.hom) (hY : IsProper Y.hom) :
      IsProper (X ⊗ Y).hom :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom Y.hom).flip hY) hX
  have h_iso {X Y : Over S} (e : X ≅ Y) (hY : IsProper Y.hom) : IsProper X.hom := by
    have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
    rw [← e.hom.w]
    exact MorphismProperty.comp_mem _ e.hom.left Y.hom inferInstance hY
  have h_fin : ∀ n : ℕ, IsProper (∏ᶜ fun _ : Fin n ↦ A).hom := by
    intro n
    induction n with
    | zero =>
      let iso0 : (∏ᶜ fun _ : Fin 0 ↦ A) ≅ 𝟙_ (Over S) :=
        { hom := toUnit _
          inv := Pi.lift Fin.elim0
          hom_inv_id := Pi.hom_ext _ _ (fun i ↦ i.elim0)
          inv_hom_id := toUnit_unique _ _ }
      exact h_iso iso0 (AbelianScheme.identity S).isProper
    | succ n ih =>
      let isoS : (∏ᶜ fun _ : Fin (n + 1) ↦ A) ≅ A ⊗ (∏ᶜ fun _ : Fin n ↦ A) :=
        { hom := lift (Pi.π _ 0) (Pi.lift fun i : Fin n ↦ Pi.π _ i.succ)
          inv := Pi.lift (Fin.cases (fst _ _) (fun i ↦ snd _ _ ≫ Pi.π _ i))
          hom_inv_id := by
            refine Pi.hom_ext _ _ (Fin.cases ?_ fun i ↦ ?_)
            · simp
            · simp
          inv_hom_id := by
            apply hom_ext
            · simp
            · apply Pi.hom_ext; intro i; simp }
      exact h_iso isoS (h_bin h_proper ih)
  have _ : IsProper (∏ᶜ fun _ : I ↦ A).hom := by
    let eqv := (Fintype.equivFin I).symm
    let isoI : (∏ᶜ fun _ : I ↦ A) ≅ (∏ᶜ fun _ : Fin (Fintype.card I) ↦ A) :=
      { hom := Pi.lift fun j ↦ Pi.π _ (eqv j)
        inv := Pi.lift fun i ↦ Pi.π _ (eqv.symm i)
        hom_inv_id := Pi.hom_ext _ _ (fun i ↦ by simp)
        inv_hom_id := Pi.hom_ext _ _ (fun j ↦ by simp) }
    exact h_iso isoI (h_fin (Fintype.card I))
  have hψ_coords (s : (κ × V) × V) (l : I) :
      (N.pull (ψ l).left).IsHomogeneousCoords (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left
        fun k : T ↦ θ s.1.1 k (comb2 s.1.1 l s.2 s.1.2) := by
    rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, hψ]
    exact he_θ s.1.1 _
  obtain ⟨M, hM, hM_coords, -⟩ :=
    exists_isLinearSystem he_pairs (.pi fun l ↦ hN.isLinearSystem.pull _)
      (fun s ↦ .pi (hψ_coords s)) h12 h21
  obtain ⟨G, hG, -⟩ := he_pairs.exists_map_of_coords
    (p := fun s ↦ Pi.lift fun l ↦ e s.1.1 (comb1 s.1.1 l s.2 s.1.2))
    hM (isProjEmbedding_pi (Pi.π _) (fun _ ↦ hN) (Pi.hom_ext _ _)) hM_coords
    fun s ↦ by
      refine IsHomogeneousCoords.pi (A := .of ℂ)
        (v := fun l k ↦ θ s.1.1 k (comb1 s.1.1 l s.2 s.1.2)) fun l ↦ ?_
      simpa [← Over.comp_left, IsHomogeneousCoords.pull_iff] using
        he_θ s.1.1 (comb1 s.1.1 l s.2 s.1.2)
  exact ⟨fun l ↦ G ≫ Pi.π _ l, fun l i y z ↦ by
    rw [← Category.assoc, hG ((i, y), z), Pi.lift_comp_π]⟩

theorem exists_rmAbelianScheme_of_maps {F V ι κ : Type} [Field F] [NumberField F]
    [FinComplexSpace V] {S : Scheme.{0}} [IsLocallyNoetherian S]
    {η : κ → (Spec (.of ℂ) ⟶ S)} (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i))
    {A : Over S} [Flat A.hom] [IsProper A.hom] [GeometricallyConnected A.hom]
    {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_sep : ∀ i : κ, IsSeparatingFamily fun v : V ↦ (lift (e i v) (𝟙 (Over.mk (η i)))).left)
    (h_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left)
    (h_reduced : New.Variety.AllSpecializeTo S fun t ↦ AlgebraicGeometry.IsReduced (pullback A.hom t))
    {f : 𝓞 F → (A ⟶ A)} {actV : κ → 𝓞 F →+* V →L[ℂ] V}
    (hf : ∀ (d : 𝓞 F) (i : κ) (z : V), e i z ≫ f d = e i (actV i d z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over S) ⟶ A)
    (hm : ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ m)
    (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    ∃ (Ab : AbelianScheme S) (_ : RMAction F Ab), Ab.toOver = A := by
  obtain ⟨hAb, hMod, -, -⟩ :=
    New.exists_isAbelianScheme (O := 𝓞 F) j hη he_sep h_sep h_reduced hf m o hm ho
  let _ : New.IsAbelianScheme A := hAb
  let _ : New.ModuleObj (𝓞 F) A := hMod
  let grpObj : GrpObj A :=
    { one := AddMonObj.zero (X := A)
      mul := AddMonObj.add (X := A)
      inv := AddGrpObj.neg (X := A)
      one_mul := AddMonObj.zero_add (X := A)
      mul_one := AddMonObj.add_zero (X := A)
      mul_assoc := AddMonObj.add_assoc (X := A)
      left_inv := AddGrpObj.left_neg (X := A)
      right_inv := AddGrpObj.right_neg (X := A) }
  let Ab : AbelianScheme S :=
    { toOver := A
      grpObj := grpObj
      isProper := inferInstance
      smooth := hAb.toSmooth
      geometricallyConnected := inferInstance }
  let rm : RMAction F Ab :=
    { act := fun a ↦
        AbelianScheme.homMk (B := Ab) (a • 𝟙 A)
          (IsAddMonHom.zero_hom (a • 𝟙 A))
          (IsAddMonHom.add_hom (a • 𝟙 A))
      act_one := AbelianScheme.toOverHom_injective (by
        simp only [AbelianScheme.toOverHom_homMk, AbelianScheme.toOverHom_id, one_smul]
        rfl)
      act_mul := fun a b ↦ AbelianScheme.toOverHom_injective (by
        simp only [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_homMk,
          ModuleObj.comp_smul, mul_smul]
        rw [Category.comp_id])
      act_add := fun a b ↦ by
        simp only [AbelianScheme.toOverHom_homMk, add_smul]
        rfl }
  exact ⟨Ab, rm, rfl⟩

end Lib.HilbertModularForms.Geometry.Engine
