module

public import Lib.BrumerStark.RitterWeiss.RichData
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import Lib.BrumerStark.RitterWeiss.GlobalDiagramBottom
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeAux
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Place Orbit Coordinates and Expansion Lemmas for `RichSelmerBridge`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

namespace Lib.BrumerStark.RitterWeiss

attribute [local instance] instMulDistribMulActionSmoothIdelesAux

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [IsGalois F H] in
lemma actPlace_q_out_eq {v : HeightOneSpectrum (𝓞 F)}
    (w : { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (g : GalG F H) :
    let D := MulAction.stabilizer (GalG F H) w.1.asIdeal
    actPlace (Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹ w.1 = actPlace g⁻¹ w.1 := by
  intro D
  have hd : g * (Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹ ∈ D :=
    QuotientGroup.rightRel_apply.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel D) g)))
  apply HeightOneSpectrum.ext
  rw [asIdeal_actPlace, asIdeal_actPlace]
  have hinv : ((Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹ : GalG F H) =
      g⁻¹ * (g * (Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹) := by group
  have hstab : (g * (Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹) • w.1.asIdeal =
      w.1.asIdeal := MulAction.mem_stabilizer_iff.mp hd
  change (Quotient.mk (QuotientGroup.rightRel D) g).out⁻¹ • w.1.asIdeal = g⁻¹ • w.1.asIdeal
  rw [hinv, mul_smul, hstab]

omit [IsGalois F H] in
open Classical in
lemma pToW_inj
    (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
    let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
    let pToW (p : (v : {v : S' // v.1 ∉ S}) × Q v.1) : HeightOneSpectrum (𝓞 H) :=
      actPlace p.2.out⁻¹ (wFin p.1.1.1).1
    Function.Injective pToW := by
  intro D Q pToW ⟨⟨v₁, hv₁⟩, q₁⟩ ⟨⟨v₂, hv₂⟩, q₂⟩ heq
  have h0 : (pToW ⟨⟨v₁, hv₁⟩, q₁⟩).asIdeal.LiesOver v₁.1.asIdeal := by
    change (actPlace q₁.out⁻¹ (wFin v₁.1).1).asIdeal.LiesOver v₁.1.asIdeal
    rw [asIdeal_actPlace]; exact liesOver_smul_asIdeal F H (wFin v₁.1).2 q₁.out⁻¹
  have h1 : (pToW ⟨⟨v₂, hv₂⟩, q₂⟩).asIdeal.LiesOver v₂.1.asIdeal := by
    change (actPlace q₂.out⁻¹ (wFin v₂.1).1).asIdeal.LiesOver v₂.1.asIdeal
    rw [asIdeal_actPlace]; exact liesOver_smul_asIdeal F H (wFin v₂.1).2 q₂.out⁻¹
  rw [← heq] at h1
  have hv12 : v₁ = v₂ := Subtype.ext <| liesOver_under_eq F H h0 h1
  subst hv12
  have hq12 : q₁ = q₂ := by
    have hid : (q₂.out * q₁.out⁻¹) • (wFin v₁.1).1.asIdeal = (wFin v₁.1).1.asIdeal := by
      have h0 := congrArg HeightOneSpectrum.asIdeal heq
      change (actPlace q₁.out⁻¹ (wFin v₁.1).1).asIdeal =
        (actPlace q₂.out⁻¹ (wFin v₁.1).1).asIdeal at h0
      rw [asIdeal_actPlace, asIdeal_actPlace] at h0
      change q₁.out⁻¹ • (wFin v₁.1).1.asIdeal = q₂.out⁻¹ • (wFin v₁.1).1.asIdeal at h0
      rw [mul_smul]
      change q₂.out • (q₁.out⁻¹ • (wFin v₁.1).1.asIdeal) = (wFin v₁.1).1.asIdeal
      rw [h0, smul_inv_smul]
    have hrel : QuotientGroup.rightRel (D v₁) q₁.out q₂.out :=
      QuotientGroup.rightRel_apply.2 (MulAction.mem_stabilizer_iff.2 hid)
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hrel
  subst hq12; rfl

open Classical in
lemma mem_range_pToW_iff
    (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (w : HeightOneSpectrum (𝓞 H)) :
    let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
    let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
    (∃ p : (v : {v : S' // v.1 ∉ S}) × Q v.1, actPlace p.2.out⁻¹ (wFin p.1.1.1).1 = w) ↔
      w ∈ primesOverFinset F H S' ∧ w ∉ primesOverFinset F H S := by
  intro D Q
  constructor
  · rintro ⟨⟨⟨v, hvS⟩, q⟩, rfl⟩
    have := (wFin v.1).2
    have hlo : (actPlace q.out⁻¹ (wFin v.1).1).asIdeal.LiesOver v.1.asIdeal := by
      rw [asIdeal_actPlace]; exact liesOver_smul_asIdeal F H (wFin v.1).2 q.out⁻¹
    refine ⟨⟨v.1, v.2, hlo⟩, fun ⟨v₀, hv₀, hlo₀⟩ ↦ hvS ((liesOver_under_eq F H hlo hlo₀) ▸ hv₀)⟩
  · rintro ⟨⟨v, hvS', hlo⟩, hwS⟩
    have hvS : v ∉ S := fun h ↦ hwS ⟨v, h, hlo⟩
    have := (wFin v).2
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal (wFin v).1.asIdeal
      (GalG F H)
    let v' : {v : S' // v.1 ∉ S} := ⟨⟨v, hvS'⟩, hvS⟩
    let q : Q v'.1 := ⟦g⟧
    refine ⟨⟨v', q⟩, HeightOneSpectrum.ext ?_⟩
    have hd : g * q.out⁻¹ ∈ D v'.1 :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
    have hq_stab : (g * q.out⁻¹) • (wFin v).1.asIdeal = (wFin v).1.asIdeal :=
      MulAction.mem_stabilizer_iff.mp hd
    rw [asIdeal_actPlace]
    change q.out⁻¹ • (wFin v).1.asIdeal = w.asIdeal
    have hinv : (q.out⁻¹ : GalG F H) = g⁻¹ * (g * q.out⁻¹) := by group
    rw [hinv, mul_smul, hq_stab, ← hg, inv_smul_smul]

lemma sum_pi_eval {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    {α : Type*} (s : Finset α) (f : α → ∀ i, M i) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

lemma sum_coind_eval {G : Type} [Group G] {D : Subgroup G} {M : Rep ℤ D}
    {α : Type*} (s : Finset α) (f : α → (Rep.coind D.subtype M).V) (g : G) :
    (∑ a ∈ s, f a).1 g = ∑ a ∈ s, (f a).1 g := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih

lemma bridge_free_W'θ {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (rd : RichDiagram F H S T C) :
    Module.Free ℤ (kernel (smoothθW F H rd.top.S' rd.top.S' rd.top.wInf rd.top.wFin)).V := by
  let S' := rd.top.S'
  have hS'_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S' → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal :=
    fun v hv ↦ hS_ram v fun h ↦ hv (rd.top.hSS' h)
  obtain ⟨γ', _, _, _, _, hSE_B', _, _, _, _, _, _, _, _, _⟩ :=
    exists_bottomDiagram F H S' S' Finset.Subset.rfl hS'_ram rd.top.hcov rd.top.wInf rd.top.wFin
  have hmono_γ' : Mono γ' := hSE_B'.mono_f
  have hinj : Function.Injective
      (kernel.ι (smoothθW F H S' S' rd.top.wInf rd.top.wFin) ≫ γ').hom.toLinearMap :=
    (Rep.mono_iff_injective _).1 (mono_comp _ _)
  have : Module.Free ℤ (smoothB F H S').V := Module.Free.pi _ _
  exact Module.Free.of_injective_of_projective_of_isPrincipalIdealRing _ hinj

lemma richJToV_comp_richVToW (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS'T : Disjoint S' T) (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
      richVToW F H S T S' wInf wFin =
      smoothFwdJ0 F H S' T S' wInf wFin ≫ Rep.piMap fun i ↦
        (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
          (smoothJLocToVLoc F H S' S' wInf wFin i ≫ smoothVLocToWLoc F H S S' wInf wFin i) := by
  dsimp only [richJToV, richVToW, richV0ToW, smoothIdelesDecompIso]
  rw [Category.assoc, biprod.map_fst_assoc, biprod.lift_fst_assoc]
  congr 1
  refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ ?_
  rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply,
    ← rep_hom_comp_apply, ← Functor.map_comp]

open Classical in
lemma bridge_vec_expand (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (e_loc : ∀ (v : S'), v.1 ∉ S → (smoothWLoc F H S S' wInf wFin (.inr v)).V)
    (δ : ((v : {v : S' // v.1 ∉ S}) ×
      Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1)))) →
      (smoothW F H S S' wInf wFin).V)
    (hδ_inl : ∀ p v, δ p (.inl v) = 0)
    (hδ_inr_ne : ∀ p v, p.1.1 ≠ v → δ p (.inr v) = 0)
    (hδ_inr_eq : ∀ v (hv : v.1 ∉ S) q g,
      ((δ ⟨⟨v, hv⟩, q⟩) (.inr v)).1 g = if (⟦g⟧ : Quotient (QuotientGroup.rightRel
        (placeDecomp F H S' wInf wFin (.inr v)))) = q then e_loc v hv else 0)
    (x : (smoothW F H S S' wInf wFin).V)
    (c : ((v : {v : S' // v.1 ∉ S}) ×
      Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1)))) → ℤ)
    (hx_inl : ∀ v, x (.inl v) = 0)
    (hx_inr_mem : ∀ v, v.1 ∈ S → x (.inr v) = 0)
    (hx_inr_notMem : ∀ v (hv : v.1 ∉ S) g,
      (x (.inr v)).1 g = c ⟨⟨v, hv⟩, ⟦g⟧⟩ • e_loc v hv) :
    letI : AddCommGroup (smoothW F H S S' wInf wFin).V := (smoothW F H S S' wInf wFin).hV1
    letI : Module ℤ (smoothW F H S S' wInf wFin).V := (smoothW F H S S' wInf wFin).hV2
    x = ∑ p, c p • δ p := by
  let (i : InfinitePlace F ⊕ S') :
      AddCommGroup (smoothWLoc F H S S' wInf wFin i).V := (smoothWLoc F H S S' wInf wFin i).hV1
  let (i : InfinitePlace F ⊕ S') :
      Module ℤ (smoothWLoc F H S S' wInf wFin i).V := (smoothWLoc F H S S' wInf wFin i).hV2
  let (i : InfinitePlace F ⊕ S') :
      AddCommGroup (Rep.coind (placeDecomp F H S' wInf wFin i).subtype
        (smoothWLoc F H S S' wInf wFin i)).V := (Rep.coind _ _).hV1
  let Q (v : S') := Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v)))
  refine funext fun i ↦ ?_
  rw [sum_pi_eval]
  cases i with
  | inl v =>
    rw [hx_inl]
    exact (Finset.sum_eq_zero fun p _ ↦ by
      change c p • δ p (.inl v) = 0
      rw [hδ_inl, smul_zero]).symm
  | inr v =>
    by_cases hv : v.1 ∈ S
    · rw [hx_inr_mem v hv]
      exact (Finset.sum_eq_zero fun p _ ↦ by
        have hne : p.1.1 ≠ v := fun h ↦ p.1.2 (h ▸ hv)
        change c p • δ p (.inr v) = 0
        rw [hδ_inr_ne p v hne, smul_zero]).symm
    · apply Subtype.ext; funext g
      erw [sum_coind_eval]
      let p₀ : (v : {v : S' // v.1 ∉ S}) × Q v.1 := ⟨⟨v, hv⟩, (⟦g⟧ : Q v)⟩
      rw [Finset.sum_eq_single p₀]
      · rw [hx_inr_notMem v hv g]
        change _ = (c p₀ • δ p₀ (.inr v)).1 g
        change _ = c p₀ • (δ p₀ (.inr v)).1 g
        rw [hδ_inr_eq v hv (⟦g⟧ : Q v) g]; simp only [↓reduceIte]; rfl
      · intro p _ hp
        by_cases hv' : p.1.1 = v
        · rcases p with ⟨⟨v', hv'p⟩, q⟩
          dsimp only at hv'; subst hv'
          have hq : q ≠ (⟦g⟧ : Q v') := fun h ↦ hp (by subst h; rfl)
          change c ⟨⟨v', hv'p⟩, q⟩ • (δ ⟨⟨v', hv'p⟩, q⟩ (.inr v')).1 g = 0
          rw [hδ_inr_eq v' hv'p q g]
          split_ifs with h
          · exact absurd h hq.symm
          · exact zsmul_zero _
        · change c p • (δ p (.inr v)).1 g = 0
          rw [hδ_inr_ne p v hv']
          change c p • (0 : (smoothWLoc F H S S' wInf wFin (.inr v)).V) = 0
          exact zsmul_zero _
      · intro hm; exact absurd (Finset.mem_univ _) hm

lemma bridge_alpha_coords
    {S T S' : Finset (HeightOneSpectrum (𝓞 F))} (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    {Vθ Wθ : Rep ℤ (GalG F H)} (vToWθ : Vθ ⟶ Wθ)
    (wθIso : Wθ ≅ kernel (smoothθW F H S S' wInf wFin))
    (u'ToVθ : smoothSUnitsRep F H S' T ⟶ Vθ)
    (hu'W : u'ToVθ ≫ vToWθ ≫ wθIso.hom ≫
        kernel.ι (smoothθW F H S S' wInf wFin) =
      smoothSUnitsToSmoothIdelesAux F H S' T ≫
        richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
        richVToW F H S T S' wInf wFin)
    (j_loc : ∀ v : S',
      letI := (wFin v.1).2
      Rep.trivial ℤ Gal((wFin v.1).1.adicCompletion H / v.1.adicCompletion F) ℤ ⟶
        localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1)
    (hj_loc : ∀ v : S',
      letI := (wFin v.1).2
      unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) ≫ j_loc v =
        Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1) ≫
        cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)) :
    let θW := smoothθW F H S S' wInf wFin
    let α_map (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T)) : Wθ.V :=
      vToWθ.hom (u'ToVθ.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))
    (∀ u (v : InfinitePlace F),
      ((kernel.ι θW).hom (wθIso.hom.hom (α_map u))) (.inl v) = 0) ∧
    (∀ u (v : S'), v.1 ∈ S →
      ((kernel.ι θW).hom (wθIso.hom.hom (α_map u))) (.inr v) = 0) ∧
    (∀ u (v : S') (hv : v.1 ∉ S) (g : GalG F H),
      letI := (wFin v.1).2
      (((kernel.ι θW).hom (wθIso.hom.hom (α_map u))) (.inr v)).1 g =
        placeOrd (actPlace g⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 •
          (eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
            (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) =
            smoothWLoc F H S S' wInf wFin (.inr v) by simp [smoothWLoc, hv])).hom
            ((j_loc v).hom 1)) := by
  classical
  let θW := smoothθW F H S S' wInf wFin
  let uToJ' := smoothSUnitsToSmoothIdelesAux F H S' T
  have hjvW := richJToV_comp_richVToW F H S T S' hS'T wInf wFin
  let α_map (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T)) : Wθ.V :=
    vToWθ.hom (u'ToVθ.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))
  have hu'W_eval (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T)) :
      (kernel.ι θW).hom (wθIso.hom.hom (α_map u)) =
        (Rep.piMap fun i ↦
          (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
            (smoothJLocToVLoc F H S' S' wInf wFin i ≫ smoothVLocToWLoc F H S S' wInf wFin i)).hom
          ((smoothFwdJ0 F H S' T S' wInf wFin).hom
            (uToJ'.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))) := by
    let u_rw : (smoothSUnitsRep F H S' T).V :=
      Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))
    have h1 : (u'ToVθ ≫ vToWθ ≫ wθIso.hom ≫ kernel.ι θW).hom u_rw =
        (uToJ' ≫ richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
          richVToW F H S T S' wInf wFin).hom u_rw := congrArg (fun φ ↦ φ.hom u_rw) hu'W
    rw [hjvW] at h1
    rw [rep_hom_comp_apply, rep_hom_comp_apply, rep_hom_comp_apply, rep_hom_comp_apply,
      rep_hom_comp_apply] at h1
    exact h1
  refine ⟨fun u v ↦ ?_, fun u v hv ↦ ?_, fun u v hv g ↦ ?_⟩
  · rw [hu'W_eval u, Rep.piMap_hom_apply]
    have h0 : smoothJLocToVLoc F H S' S' wInf wFin (.inl v) ≫
        smoothVLocToWLoc F H S S' wInf wFin (.inl v) = 0 := by
      have := infPlaceOver_liesOver F H (wInf v)
      refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
      exact ConcreteCategory.congr_hom (Rep.splittingModuleIncl_comp_splittingModuleProj
        (infiniteLocalUnitsRep (F := F) (H := H) v (wInf v).1)
        (infiniteLocalFundamentalClass (F := F) (H := H) v (wInf v).1)) x
    rw [h0, Functor.map_zero]; rfl
  · rw [hu'W_eval u, Rep.piMap_hom_apply]
    have h0 : smoothJLocToVLoc F H S' S' wInf wFin (.inr v) ≫
        smoothVLocToWLoc F H S S' wInf wFin (.inr v) = 0 := by
      have := (wFin v.1).2
      have hz : Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) ≫
          Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1)) = 0 := by
        rw [← Rep.resMap_comp, Rep.splittingModuleIncl_comp_splittingModuleProj]; rfl
      simp only [smoothJLocToVLoc, smoothVLocToWLoc, v.2, hv, ↓reduceDIte, Category.assoc]
      rw [reassoc_of% hz, zero_comp, comp_zero]
    rw [h0, Functor.map_zero]; rfl
  · have := (wFin v.1).2
    let u_rw := (smoothSUnitsEquiv F H S' T).symm (Additive.toMul u)
    rw [hu'W_eval u, Rep.piMap_hom_apply]
    change (smoothJLocToVLoc F H S' S' wInf wFin (.inr v) ≫
        smoothVLocToWLoc F H S S' wInf wFin (.inr v)).hom
      (((smoothFwdJ0 F H S' T S' wInf wFin).hom (uToJ'.hom (Additive.ofMul u_rw)) (.inr v)).1 g) = _
    have hfwd : ((smoothFwdJ0 F H S' T S' wInf wFin).hom (uToJ'.hom (Additive.ofMul u_rw))
        (.inr v)).1 g =
        (smoothToLoc F H S' T S' wInf wFin (.inr v)).hom
          ((smoothIdelesRepAux F H S' T).ρ g (uToJ'.hom (Additive.ofMul u_rw))) := by
      dsimp only [smoothFwdJ0]; rw [Rep.piLift_hom_apply]; rfl
    rw [hfwd]
    let eq_to_loc : Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
        (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) ⟶
        smoothWLoc F H S S' wInf wFin (.inr v) :=
      eqToHom (by simp [smoothWLoc, hv])
    have hcomp : smoothToLoc F H S' T S' wInf wFin (.inr v) ≫
        (smoothJLocToVLoc F H S' S' wInf wFin (.inr v) ≫
          smoothVLocToWLoc F H S S' wInf wFin (.inr v)) =
        smoothToFinUnits F H S' T v.1 (wFin v.1).1 ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) ≫ j_loc v) ≫
          eq_to_loc := by
      have hres := congrArg (fun m ↦ smoothToFinUnits F H S' T v.1 (wFin v.1).1 ≫ m ≫ eq_to_loc)
        ((congrArg (Rep.resMap (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1))
          (hj_loc v)).trans (Rep.resMap_comp _ _ _))
      refine Eq.trans ?_ hres.symm
      simp only [smoothToLoc, smoothJLocToVLoc, smoothVLocToWLoc, v.2, hv, ↓reduceDIte,
        Category.assoc, eqToHom_trans_assoc]
      rfl
    rw [← rep_hom_comp_apply, hcomp]
    have hval_eq : (unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H)).hom
        ((smoothToFinUnits F H S' T v.1 (wFin v.1).1).hom
          ((smoothIdelesRepAux F H S' T).ρ g (uToJ'.hom (Additive.ofMul u_rw)))) =
        placeOrd (actPlace g⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 := by
      have hsm : (smoothIdelesRepAux F H S' T).ρ g (uToJ'.hom (Additive.ofMul u_rw)) =
          uToJ'.hom (Additive.ofMul (g • u_rw)) :=
        (Rep.hom_comm_apply uToJ' g (Additive.ofMul u_rw)).symm
      rw [hsm]
      have hcoord : Additive.toMul (α := ((wFin v.1).1.adicCompletion H)ˣ)
          ((smoothToFinUnits F H S' T v.1 (wFin v.1).1).hom
            (uToJ'.hom (Additive.ofMul (g • u_rw)))) =
          Units.map (algebraMap H ((wFin v.1).1.adicCompletion H)).toMonoidHom (g • u_rw).1 := by
        rw [smoothToFinUnits_apply_toMul]
        apply Units.ext
        change ((wFin v.1).1.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 H) H (g • u_rw).1) :
          (wFin v.1).1.adicCompletion H) = _
        rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
      have harg : (smoothToFinUnits F H S' T v.1 (wFin v.1).1).hom
            (uToJ'.hom (Additive.ofMul (g • u_rw))) =
          Additive.ofMul (Units.map (algebraMap H ((wFin v.1).1.adicCompletion H)).toMonoidHom
            (g • u_rw).1) :=
        Additive.toMul.injective hcoord
      rw [harg]
      refine (placeOrd_eq_unitsValuationHom F H v.1 (wFin v.1).1 (g • u_rw).1).trans ?_
      have hu1 : (u_rw.1 : Hˣ) = (Additive.toMul u).1.1 :=
        congrArg (fun y ↦ y.1.1) ((smoothSUnitsEquiv F H S' T).apply_symm_apply (Additive.toMul u))
      have hact := placeOrd_actPlace g (actPlace g⁻¹ (wFin v.1).1) u_rw.1
      rw [← actPlace_mul, mul_inv_cancel, actPlace_one] at hact
      rw [← hu1]
      exact hact
    have hn : (placeOrd (actPlace g⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 : ℤ) =
        placeOrd (actPlace g⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 • (1 : ℤ) := by simp
    change eq_to_loc.hom ((j_loc v).hom
      ((unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H)).hom
        ((smoothToFinUnits F H S' T v.1 (wFin v.1).1).hom
          ((smoothIdelesRepAux F H S' T).ρ g (uToJ'.hom (Additive.ofMul u_rw)))))) = _
    rw [hval_eq]
    conv_lhs => rw [hn, map_zsmul, map_zsmul]


end Lib.BrumerStark.RitterWeiss
