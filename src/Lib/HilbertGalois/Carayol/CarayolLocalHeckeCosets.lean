module

public import Lib.HilbertGalois.Carayol.ExistsCarayolHeckeRelation
public import Lib.HilbertGalois.Interface.QuaternionJL
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Local Carayol Hecke coset representatives via `New.basicCosetRep`

Constructs the canonical adelic Hecke representatives `carayolCosetElem D v φ_v A : D.QuatAdelic`
for every subspace `A ≤ (ResField v)²` at a split finite place `v` of `F`:
* `A = ⊥` (`dim 0`): `1` (identity leg `π₁`),
* `L : CarayolDim1Subspace v` (`dim 1`, `v.q + 1` lines): transpose of `New.basicCosetRep L.1`
  embedded at `v` via `D.singleQuatUnit v ∘ φ_v.symm`,
* `A = ⊤` (`dim 2`): `D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)` (central `S_v`).

Proves that the `v.q + 1` elements `carayolCosetElem D v φ_v L.1` form an exact complete system
of left `K`-coset representatives for `K · diag(ϖ_v, 1) · K` whenever `IsMaximalCompactAt D K v φ_v`,
identifying `indefQuatHeckeT D v φ_v K f` with the sum over `L : CarayolDim1Subspace v`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section LocalHeckeCosets

variable {F : Type} [Field F] [NumberField F]

/-- Canonical adelic Hecke element in `D.QuatAdelic` attached to a subspace `A ≤ (ResField v)²` at
a split finite place `v`: `1` at `⊥`, `singleQuatUnit v (φ_v⁻¹ (basicCosetRep A)ᵀ)` on lines, and
central `diag(ϖ_v, ϖ_v)` at `⊤`. -/
def carayolCosetElem (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (A : Submodule (New.ResField v) (Fin 2 → New.ResField v)) : D.QuatAdelic :=
  if A = ⊥ then 1
  else if A = ⊤ then D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)
  else D.singleQuatUnit v
    (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep A)))

/-- Leg-indexed Hecke translation elements on `CarayolLegIdx (CarayolDim1Subspace v) Unit`:
`.inl () ↦ 1`, `.inr (.inl L) ↦ carayolCosetElem D v φ_v L.1`,
`.inr (.inr ()) ↦ diag(ϖ_v, ϖ_v)`. -/
def carayolLegToCosetElem (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    CarayolLegIdx (CarayolDim1Subspace v) Unit → D.QuatAdelic
  | .inl () => 1
  | .inr (.inl L) => carayolCosetElem D v φ_v L.1
  | .inr (.inr ()) => D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)

private lemma evalAt_singleQuatUnit_self (D : QuatAlg F)
    (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F)
    {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) :
    D.evalAt w (D.singleQuatUnit v u) = 1 := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

private lemma quatAdelic_ext {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y := by
  apply Units.ext
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)
  · ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w)
  · ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)
  · ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w)

private lemma commute_singleQuatUnit_of_evalAt_eq_one (D : QuatAlg F) (v : New.FinPlace F)
    {k' : D.QuatAdelic} (hk' : D.evalAt v k' = 1) (u : (D.atFinPlace v)ˣ) :
    k' * D.singleQuatUnit v u = D.singleQuatUnit v u * k' := by
  refine quatAdelic_ext fun w ↦ ?_
  by_cases hw : w = v
  · subst hw; simp [map_mul, hk', evalAt_singleQuatUnit_self]
  · simp [map_mul, evalAt_singleQuatUnit_ne D hw]

private lemma units_map_symm_cancel (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (g : GL (Fin 2) (New.LocField v)) :
    Units.map φ_v.toMonoidHom (Units.map φ_v.symm.toMonoidHom g) = g :=
  Units.ext (φ_v.apply_symm_apply g.val)

private lemma units_map_cancel (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (u : (D.atFinPlace v)ˣ) :
    Units.map φ_v.symm.toMonoidHom (Units.map φ_v.toMonoidHom u) = u :=
  Units.ext (φ_v.symm_apply_apply u.val)

private lemma transposeGL_transposeGL {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (g : GL n R) :
    New.transposeGL (New.transposeGL g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)

private lemma transposeGL_mul {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (g h : GL n R) :
    New.transposeGL (g * h) = New.transposeGL h * New.transposeGL g :=
  Units.ext (Matrix.transpose_mul g.val h.val)

private lemma transposeGL_inv {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (g : GL n R) :
    New.transposeGL g⁻¹ = (New.transposeGL g)⁻¹ :=
  Units.ext rfl

private lemma transposeGL_mem_localIntGL (v : New.FinPlace F) (g : GL (Fin 2) (New.LocField v)) :
    New.transposeGL g ∈ New.localIntGL (Fin 2) v ↔ g ∈ New.localIntGL (Fin 2) v := by
  simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
    ← transposeGL_inv]
  exact and_congr forall_comm forall_comm

private lemma diag_varpi_one_mem_basicDoubleCoset (v : New.FinPlace F) :
    TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] ∈
      New.basicDoubleCoset (Fin 2) v 1 := by
  have heq : TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] =
      New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then New.uniformizer v else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v) ({0} : Finset (Fin 2))

private lemma mem_K_of_mem_localIntGL {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v : New.FinPlace F}
    {φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hmax : IsMaximalCompactAt D K v φ_v) {M : GL (Fin 2) (New.LocField v)}
    (hM : M ∈ New.localIntGL (Fin 2) v) :
    D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom M) ∈ K := by
  obtain ⟨M₀, rfl⟩ := hM
  exact hmax.1 M₀

private lemma evalAt_mem_localIntGL_of_mem_K {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v : New.FinPlace F}
    {φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hmax : IsMaximalCompactAt D K v φ_v) {k : D.QuatAdelic} (hk : k ∈ K) :
    Units.map φ_v.toMonoidHom (D.evalAt v k) ∈ New.localIntGL (Fin 2) v :=
  hmax.2 k hk

private lemma basicCosetRep_mem_dim1 (v : New.FinPlace F) (L : CarayolDim1Subspace v) :
    New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
  Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
    (New.basicCosetRep_mem_basicDoubleCoset L.1)

private lemma carayolCosetElem_of_dim1 (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (L : CarayolDim1Subspace v) :
    carayolCosetElem D v φ_v L.1 = D.singleQuatUnit v
      (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))) := by
  have hbot : L.1 ≠ ⊥ := fun h ↦ by
    have h0 := L.2
    rw [h, finrank_bot] at h0
    exact absurd h0 (by decide)
  have htop : L.1 ≠ ⊤ := fun h ↦ by
    have h2 := L.2
    rw [h, finrank_top, Module.finrank_fin_fun] at h2
    exact absurd h2 (by decide)
  simp [carayolCosetElem, hbot, htop]

/-- For every 1-dimensional line `L : CarayolDim1Subspace v`, `carayolCosetElem D v φ_v L.1` lies
in the double coset `K · diag(ϖ_v, 1) · K` whenever `K` is maximal compact at `v`. -/
theorem carayolCosetElem_mem_doubleCoset (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v φ_v)
    (L : CarayolDim1Subspace v) :
    carayolCosetElem D v φ_v L.1 ∈
      DoubleCoset.doubleCoset (D.diagAtPlace v φ_v (New.uniformizer v) 1) (K : Set D.QuatAdelic) K := by
  have hx_mem : New.transposeGL (New.basicCosetRep L.1) ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    New.transposeGL_mem_basicDoubleCoset.mpr (basicCosetRep_mem_dim1 v L)
  rw [New.basicDoubleCoset_eq (diag_varpi_one_mem_basicDoubleCoset v), DoubleCoset.mem_doubleCoset] at hx_mem
  obtain ⟨k₁, hk₁, k₂, hk₂, h_eq⟩ := hx_mem
  refine DoubleCoset.mem_doubleCoset.mpr ⟨_, mem_K_of_mem_localIntGL hmax hk₁,
    _, mem_K_of_mem_localIntGL hmax hk₂, ?_⟩
  rw [carayolCosetElem_of_dim1, h_eq, map_mul, map_mul, map_mul, map_mul]
  rfl

/-- The `v.q + 1` elements `carayolCosetElem D v φ_v L.1` (`L : CarayolDim1Subspace v`) form a
complete set of distinct left `K`-coset representatives of `K · diag(ϖ_v, 1) · K`, so for every
right `K`-invariant function `f : UpperHalfPlane → D.QuatAdelic → V`,
`indefQuatHeckeT D v φ_v K f z g = ∑ L, f z (g * carayolCosetElem D v φ_v L.1)`. -/
theorem indefQuatHeckeT_eq_sum_carayolDim1Subspace (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {K : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K v φ_v)
    [Fintype (CarayolDim1Subspace v)]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : UpperHalfPlane → D.QuatAdelic → V)
    (hfK : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f z (g * u) = f z g)
    (z : UpperHalfPlane) (g : D.QuatAdelic) :
    indefQuatHeckeT D v φ_v K f z g =
      ∑ L : CarayolDim1Subspace v, f z (g * carayolCosetElem D v φ_v L.1) := by
  classical
  let g₀ := D.diagAtPlace v φ_v (New.uniformizer v) 1
  let reps : CarayolDim1Subspace v → D.QuatAdelic := fun L ↦ carayolCosetElem D v φ_v L.1
  have hmem : ∀ L, reps L ∈ DoubleCoset.doubleCoset g₀ (K : Set D.QuatAdelic) K :=
    carayolCosetElem_mem_doubleCoset D v φ_v hmax
  have hinj : Function.Injective fun L ↦ (reps L : D.QuatAdelic ⧸ K) := by
    intro L₁ L₂ hq
    have hK : (reps L₁)⁻¹ * reps L₂ ∈ K := QuotientGroup.eq.mp hq
    have hint := evalAt_mem_localIntGL_of_mem_K hmax hK
    have hev : Units.map φ_v.toMonoidHom (D.evalAt v ((reps L₁)⁻¹ * reps L₂)) =
        New.transposeGL (New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹) := by
      apply Units.ext
      simp [reps, carayolCosetElem_of_dim1, evalAt_singleQuatUnit_self, New.transposeGL,
        Matrix.transpose_mul]
    rw [hev, transposeGL_mem_localIntGL, New.mul_inv_mem_localIntGL_iff
      (basicCosetRep_mem_dim1 v L₂) (basicCosetRep_mem_dim1 v L₁),
      New.residueKer_basicCosetRep, New.residueKer_basicCosetRep] at hint
    exact Subtype.ext hint.symm
  have hcover : ∀ x ∈ DoubleCoset.doubleCoset g₀ (K : Set D.QuatAdelic) K,
      ∃ L, (reps L : D.QuatAdelic ⧸ K) = x := by
    intro x hx
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    let M₁ := Units.map φ_v.toMonoidHom (D.evalAt v k₁)
    have hM₁ : M₁ ∈ New.localIntGL (Fin 2) v := evalAt_mem_localIntGL_of_mem_K hmax hk₁
    let k_v := D.singleQuatUnit v (D.evalAt v k₁)
    have hk_v : k_v ∈ K := by
      have h := mem_K_of_mem_localIntGL hmax hM₁
      rwa [show Units.map φ_v.symm.toMonoidHom M₁ = D.evalAt v k₁ from Units.ext (by simp [M₁])] at h
    let k' := k_v⁻¹ * k₁
    have hk' : k' ∈ K := K.mul_mem (K.inv_mem hk_v) hk₁
    have hk'_ev : D.evalAt v k' = 1 := by
      dsimp [k', k_v]
      rw [map_mul, map_inv, evalAt_singleQuatUnit_self, inv_mul_cancel]
    have hcomm : k' * g₀ = g₀ * k' := commute_singleQuatUnit_of_evalAt_eq_one D v hk'_ev _
    let X := M₁ * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]
    have hX : X ∈ New.basicDoubleCoset (Fin 2) v 1 := by
      rw [← mul_one X]
      exact New.mul_mul_mem_basicDoubleCoset (diag_varpi_one_mem_basicDoubleCoset v)
        hM₁ (New.localIntGL (Fin 2) v).one_mem
    let Y := New.transposeGL X
    have hY : Y ∈ New.basicDoubleCoset (Fin 2) v 1 := New.transposeGL_mem_basicDoubleCoset.mpr hX
    let L : CarayolDim1Subspace v := ⟨New.residueKer Y.val, New.finrank_residueKer hY⟩
    refine ⟨L, QuotientGroup.eq.mpr ?_⟩
    have hdiff_v : (reps L)⁻¹ * (k_v * g₀) =
        D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom
          (New.transposeGL (Y * (New.basicCosetRep L.1)⁻¹))) := by
      have hk_v_eq : k_v * g₀ = D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom X) := by
        dsimp [k_v, g₀, QuatAlg.diagAtPlace, M₁, X]
        rw [← map_mul]
        congr 1
        apply Units.ext
        simp
      dsimp only [reps]
      rw [hk_v_eq, carayolCosetElem_of_dim1, ← map_inv, ← map_mul, ← map_inv, ← map_mul,
        transposeGL_mul, ← transposeGL_inv, transposeGL_transposeGL]
    have hK_v : (reps L)⁻¹ * (k_v * g₀) ∈ K := by
      rw [hdiff_v]
      refine mem_K_of_mem_localIntGL hmax ((transposeGL_mem_localIntGL v _).mpr ?_)
      exact (New.mul_inv_mem_localIntGL_iff hY (basicCosetRep_mem_dim1 v L)).mpr
        (New.residueKer_basicCosetRep L.1).symm
    have hdecomp : (reps L)⁻¹ * (k₁ * g₀ * k₂) = ((reps L)⁻¹ * (k_v * g₀)) * (k' * k₂) := by
      have hk₁_eq : k₁ = k_v * k' := by simp [k']
      calc (reps L)⁻¹ * (k₁ * g₀ * k₂)
          = (reps L)⁻¹ * (k_v * (k' * g₀) * k₂) := by rw [hk₁_eq]; group
        _ = (reps L)⁻¹ * (k_v * (g₀ * k') * k₂) := by rw [hcomm]
        _ = ((reps L)⁻¹ * (k_v * g₀)) * (k' * k₂) := by group
    rw [hdecomp]
    exact K.mul_mem hK_v (K.mul_mem hk' hk₂)
  have hmatch : ∀ w : DoubleCoset.DecompQuotient K K g₀,
      ∃ L : CarayolDim1Subspace v, (reps L : D.QuatAdelic ⧸ K) = ((w.out : D.QuatAdelic) * g₀) :=
    fun w ↦ hcover _ (DoubleCoset.mem_doubleCoset.mpr ⟨w.out, w.out.2, 1, K.one_mem, by simp⟩)
  choose ψ hψ using hmatch
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h ↦
    DoubleCoset.mk_out_mul_injective K K g₀
      ((hψ w₁).symm.trans ((congrArg (fun L ↦ (reps L : D.QuatAdelic ⧸ K)) h).trans (hψ w₂)))
  have hψ_surj : Function.Surjective ψ := fun L ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp (hmem L)
    let w : DoubleCoset.DecompQuotient K K g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul _ (⟨k₁, hk₁⟩ : K)
    have hn' : g₀⁻¹ * (n : D.QuatAdelic) * g₀ ∈ K := DoubleCoset.conj_mem_of_stabilizer g₀ n
    have hout : (w.out : D.QuatAdelic) = k₁ * n := by
      simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq : ((w.out : D.QuatAdelic) * g₀ : D.QuatAdelic ⧸ K) = reps L := by
      rw [QuotientGroup.eq, heq, hout]
      have hcalc : (k₁ * (n : D.QuatAdelic) * g₀)⁻¹ * (k₁ * g₀ * k₂) =
          (g₀⁻¹ * (n : D.QuatAdelic) * g₀)⁻¹ * k₂ := by group
      rw [hcalc]
      exact K.mul_mem (K.inv_mem hn') hk₂
    exact ⟨w, hinj ((hψ w).trans hq)⟩
  have : Finite (DoubleCoset.DecompQuotient K K g₀) := Finite.of_injective ψ hψ_inj
  let : Fintype (DoubleCoset.DecompQuotient K K g₀) := Fintype.ofFinite _
  change (quatHeckeOp g₀ K (f z)) g = ∑ L : CarayolDim1Subspace v, f z (g * reps L)
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  refine Fintype.sum_bijective ψ ⟨hψ_inj, hψ_surj⟩ _ _ fun w ↦ ?_
  have hu : (reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀) ∈ K := QuotientGroup.eq.mp (hψ w)
  have hmul : (w.out : D.QuatAdelic) * g₀ = reps (ψ w) * ((reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g₀)) := by
    group
  change f z (g * ((w.out : D.QuatAdelic) * g₀)) = f z (g * reps (ψ w))
  rw [hmul, ← mul_assoc, hfK _ hu]

/-- At every place `u ≠ v`, `carayolCosetElem D v φ_v A` has component `1`, while at `v` the
transpose of its matrix under `φ_v` lies in `New.basicDoubleCoset (Fin 2) v (finrank A)` with
reduction kernel `A` (`New.residueKer`). -/
theorem carayolCosetElem_local_props (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (A : Submodule (New.ResField v) (Fin 2 → New.ResField v)) :
    (∀ u : New.FinPlace F, u ≠ v → D.evalAt u (carayolCosetElem D v φ_v A) = 1) ∧
    New.transposeGL (Units.map φ_v.toMonoidHom (D.evalAt v (carayolCosetElem D v φ_v A))) ∈
      New.basicDoubleCoset (Fin 2) v (Module.finrank (New.ResField v) A) ∧
    New.residueKer
      (New.transposeGL (Units.map φ_v.toMonoidHom (D.evalAt v (carayolCosetElem D v φ_v A)))).val =
      A := by
  by_cases hbot : A = ⊥
  · subst hbot
    simp only [carayolCosetElem, ↓reduceIte, finrank_bot]
    refine ⟨fun _ _ ↦ map_one _, ?_, ?_⟩
    · have h1 : New.transposeGL (Units.map φ_v.toMonoidHom (D.evalAt v 1)) =
          New.diagGL (fun i : Fin 2 ↦ if i ∈ (∅ : Finset (Fin 2)) then New.uniformizer v else 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1]
      simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v) (∅ : Finset (Fin 2))
    · have h1 : (New.transposeGL (Units.map φ_v.toMonoidHom (D.evalAt v 1))).val =
          (New.diagGL (fun i : Fin 2 ↦ if i ∈ (∅ : Finset (Fin 2)) then New.uniformizer v else 1)).val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h0 := New.finrank_residueKer_diagGL (New.v_uniformizer v) (∅ : Finset (Fin 2))
      simp only [Finset.card_empty] at h0
      rw [h1]
      exact Submodule.finrank_eq_zero.mp h0
  · by_cases htop : A = ⊤
    · subst htop
      simp only [carayolCosetElem, hbot, ↓reduceIte, QuatAlg.diagAtPlace, finrank_top, Module.finrank_fin_fun]
      have hd_eq : New.transposeGL (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]) =
          New.diagGL (fun i : Fin 2 ↦ if i ∈ (Finset.univ : Finset (Fin 2)) then New.uniformizer v else 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      refine ⟨fun u hu ↦ evalAt_singleQuatUnit_ne D hu _, ?_, ?_⟩
      · rw [evalAt_singleQuatUnit_self, units_map_symm_cancel, hd_eq]
        simpa using New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer v) (Finset.univ : Finset (Fin 2))
      · rw [evalAt_singleQuatUnit_self, units_map_symm_cancel, hd_eq]
        exact Submodule.eq_top_of_finrank_eq
          ((New.finrank_residueKer_diagGL (New.v_uniformizer v) (Finset.univ : Finset (Fin 2))).trans (by simp))
    · simp only [carayolCosetElem, hbot, htop, ↓reduceIte]
      refine ⟨fun u hu ↦ evalAt_singleQuatUnit_ne D hu _, ?_, ?_⟩
      · rw [evalAt_singleQuatUnit_self, units_map_symm_cancel, transposeGL_transposeGL]
        exact New.basicCosetRep_mem_basicDoubleCoset A
      · rw [evalAt_singleQuatUnit_self, units_map_symm_cancel, transposeGL_transposeGL]
        exact New.residueKer_basicCosetRep A

end LocalHeckeCosets

end Lib.HilbertGalois.Carayol
