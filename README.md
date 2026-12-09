# Pythagoras' Theorem in Lean 4

This project proves the Pythagorean theorem in Lean 4, using Mathlib, and
explains the proof in plain English. It was written for the TaskMarket task
`TSK-493X525V`.

## What is proved

The main file is `LeanPythagoras/Pythagoras.lean`. It contains two theorems
and one concrete check:

* `pythagoras`: in any real inner product space, if two vectors `x` and `y`
  are orthogonal, then `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`.
* `pythagoras_points`: for points `A`, `B`, `C` in the Euclidean plane, if
  the triangle is right angled at `B`, then
  `dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2`.
* A worked example: the vector `(3, 4)` has squared length `25`, the
  familiar 3-4-5 triangle.

The proof is written out in real steps. It expands an inner product,
uses orthogonality, and converts inner products back into squared lengths.
It is not a one line restatement of a Pythagoras theorem that already
exists in Mathlib.

## Versions and how to check it

* Lean: 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
* Mathlib: v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
* Lake: 5.0.0

To check the proof, run this in the project directory:

```
lake build
```

The first build also needs the prebuilt Mathlib files. They are fetched
with `lake exe cache get` and are already present in this checkout. A clean
build only compiles the files of this project itself, which takes a few
seconds once the Mathlib cache is in place.

`lake build` succeeds with no errors. The file contains no unfinished
proof placeholders. The `#print axioms` commands at the end of the proof
file report:

```
'pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
'pythagoras_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three are Lean's standard axioms. No new axioms are introduced.

## The proof, step by step, in plain English

Here is how the proof works, line by line, for a reader who knows school
geometry but no Lean. The Lean code is in `LeanPythagoras/Pythagoras.lean`.

### The statement

```lean
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

In words: take any space `E` where vectors have lengths and angles, in the
way the ordinary plane does. Such a space is called a real inner product
space. Take two vectors `x` and `y` in it. The symbol `⟪x, y⟫_ℝ` is the
inner product, also called the dot product, of `x` and `y`. The symbol
`‖x‖` is the length, or norm, of `x`. The assumption `h` says the dot
product of `x` and `y` is zero, which is the algebraic way of saying that
`x` and `y` are perpendicular. The conclusion says that the squared length
of the sum `x + y` equals the sum of the squared lengths of `x` and `y`.
That is exactly the Pythagorean theorem: the hypotenuse squared equals the
sum of the squares of the two legs.

Note that the statement is deliberately general. It does not mention
coordinates at all. It works in the plane, in three dimensional space, and
in any other real inner product space.

### Step 1: orthogonality is symmetric

```lean
have hcomm : ⟪y, x⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact h
```

If `x` is perpendicular to `y`, then `y` is perpendicular to `x`. The
dot product does not care about the order of its two arguments, which is
what the Mathlib fact `real_inner_comm` says. So from the assumption `h`,
which says `⟪x, y⟫_ℝ = 0`, we also get `⟪y, x⟫_ℝ = 0`. We will need both
versions below, because the expansion produces one mixed term of each kind.

### Step 2: expand the dot product of `x + y` with itself

```lean
have expand : ⟪x + y, x + y⟫_ℝ
    = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  ring
```

This is the heart of the proof, and it is pure algebra. The dot product
is linear in each argument, which means it distributes over addition, just
like ordinary multiplication distributes over addition. Expanding
`(x + y) dot (x + y)` therefore gives four terms: `x` dotted with `x`,
`x` dotted with `y`, `y` dotted with `x`, and `y` dotted with `y`. In
school algebra, this is the same step as expanding
`(a + b) * (a + b) = a * a + a * b + b * a + b * b`. The three rewrites
apply the distributivity rules (`inner_add_left` and `inner_add_right`),
and `ring` tidies up the grouping of the sum.

### Step 3: turn the squared length into a dot product, and finish

```lean
rw [← real_inner_self_eq_norm_sq (x + y), expand, h, hcomm,
  real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y]
ring
```

A basic fact connects lengths and dot products: the squared length of a
vector equals the dot product of the vector with itself. In symbols,
`‖v‖ ^ 2 = ⟪v, v⟫_ℝ`. The Mathlib fact `real_inner_self_eq_norm_sq`
states exactly that.

So the proof proceeds like this. First, replace `‖x + y‖ ^ 2` by
`⟪x + y, x + y⟫_ℝ`. Then replace that by the four term expansion from
Step 2. The two mixed terms are `⟪x, y⟫_ℝ` and `⟪y, x⟫_ℝ`, and both are
zero by the assumption and by Step 1, so they disappear. The two remaining
terms are `⟪x, x⟫_ℝ` and `⟪y, y⟫_ℝ`, which turn back into `‖x‖ ^ 2` and
`‖y‖ ^ 2`. What is left is `‖x‖ ^ 2 + 0 + 0 + ‖y‖ ^ 2`, which is
`‖x‖ ^ 2 + ‖y‖ ^ 2`, and the final `ring` step confirms that this plain
arithmetic is correct.

In short: expand, delete the two cross terms using perpendicularity, and
read off the answer.

### The version for points in the plane

```lean
theorem pythagoras_points {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪A - B, C - B⟫_ℝ = 0) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2
```

This is the same theorem in the form most people meet at school.
`EuclideanSpace ℝ (Fin 2)` is Lean's name for the ordinary plane: pairs
of real numbers with the usual notion of length. `A`, `B` and `C` are
points in that plane. The assumption says that the vector from `B` to `A`
is perpendicular to the vector from `B` to `C`, so the angle at `B` is a
right angle. The conclusion says that the squared distance from `A` to `C`,
the hypotenuse, equals the sum of the squared distances from `A` to `B`
and from `B` to `C`.

The proof translates the point version into the vector version:

1. A distance is the length of a difference: `dist A C` is `‖A - C‖`, and
   similarly for the other two sides. This is the Mathlib fact
   `dist_eq_norm`.
2. The side `A - C` can be split into the two legs:
   `A - C = (A - B) + (B - C)`. This is a plain rearrangement, proved by
   the `abel` tactic, which handles addition and subtraction.
3. The two legs are perpendicular as well: `B - C` is the negative of
   `C - B`, and negating one side of a dot product negates the result, so
   the assumption gives `⟪A - B, B - C⟫_ℝ = 0`.
4. Now the vector theorem applies directly to the legs `A - B` and
   `B - C`. The only remaining detail is that `‖B - C‖` equals
   `‖C - B‖`, because reversing a vector does not change its length.

### The 3-4-5 example

The file ends with a concrete check: the vector `(3, 4)` has squared
length `25`. The length of a vector in the plane is the square root of
the sum of the squares of its coordinates, so the squared length is
`3 ^ 2 + 4 ^ 2 = 9 + 16 = 25`. This is the same computation a school
student does for the 3-4-5 triangle, and Lean verifies it.

## How Lean works, for beginners

Lean is a proof assistant: a programming language in which you write
mathematical definitions, statements and proofs, and the computer checks
every step of the proof for you. If a step is wrong, Lean reports an
error. If the whole file compiles, the proof is correct, with nothing left
to trust except the small checker itself and the axioms the proof uses.

### Propositions are types, proofs are programs

Lean is built on type theory. Every expression has a type, such as
`ℕ` for natural numbers or `ℝ` for real numbers. A mathematical
statement, like `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`, is also a type: the
type of proofs of that statement. To prove the statement is to write a
program that has that type. This idea is called the Curry-Howard
correspondence, and it is the reason a proof in Lean is an object the
computer can check mechanically, in the same way a compiler checks that
a program has the right types.

In practice you write a theorem like this:

```lean
theorem pythagoras {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  ...
```

The part before `:= by` is the statement, and the part after it is the
proof. The names in curly brackets are implicit arguments that Lean
fills in by itself, and `h` is the name of the assumption, which the
proof may use.

### Tactics

A proof in Lean is usually written as a sequence of tactics. A tactic
is a command that transforms the current goal. The goal is what remains
to be proved, and you watch it change after each tactic. A few tactics
used in this project:

* `have h : statement := by ...` introduces a new intermediate fact
  with the name `h`, proved by the tactics that follow it.
* `rw [fact]` rewrites the goal using an equation. For example,
  `rw [real_inner_comm]` replaces a dot product by the same dot product
  with its arguments swapped.
* `exact h` finishes the goal when `h` is already exactly what is
  needed.
* `ring` proves identities that follow from the rules of addition and
  multiplication, such as rearranging a sum.
* `abel` proves identities that follow from the rules of addition and
  subtraction.
* `norm_num` proves concrete numerical facts, such as `9 + 16 = 25`.
* `simp` simplifies the goal using a collection of basic rewrite rules.

You do not have to guess what the goal looks like: the Lean editor shows
it to you after every step, so writing a proof feels like working through
a calculation with the computer keeping track of the bookkeeping.

### The kernel

Tactics are powerful, but they are not trusted. A tactic only builds a
proof term, and then Lean's kernel, a small and carefully written
checker at the core of the system, rechecks that term from scratch. If
the term does not actually prove the statement, the kernel rejects it.
This design is what makes Lean trustworthy: even if a tactic had a bug,
it could not smuggle a false proof past the kernel, because the kernel
independently verifies the result.

Two related commands are useful to know. `#print axioms` lists the
axioms a theorem depends on. `#check` shows the type of a name. Neither
changes anything; they only display information.

### Mathlib

Mathlib is Lean's mathematical library, built by a large community. It
contains definitions and proved theorems covering most of undergraduate
mathematics and much more: numbers, algebra, analysis, topology, geometry
and many other areas. When this project writes
`import Mathlib.Analysis.InnerProductSpace.Basic`, it makes available
everything that file and the files it depends on provide, including the
definition of inner product spaces, the distributivity of the inner
product, and the link between norms and inner products. Lake, Lean's
project manager, downloads the right version of Mathlib and keeps it
consistent with the Lean version, which is why the versions at the top
of this file matter.

## Where Lean is used beyond this

* **Research mathematics.** Mathematicians use Lean to formalize deep
  results, so that every detail is checked by the computer. Examples
  include the Liquid Tensor Experiment, a major formalization project
  led by Peter Scholze, and the ongoing project to formalize the proof
  of Fermat's Last Theorem. Formalization also catches gaps: a proof
  that looks complete on paper sometimes turns out to need an extra
  argument, and Lean finds those places.
* **Verifying software.** Programs can be modelled in Lean and proved
  correct, so that they always return the right answer or never reach a
  bad state. This is valuable for security critical code, compilers and
  system software. Tools such as Aeneas translate Rust programs into
  Lean so that their behavior can be verified there.
* **Verifying hardware.** Chip designs and arithmetic circuits are
  checked with proof assistants to make sure they compute correctly.
  A single hardware bug can be enormously expensive once a chip is
  manufactured, so machine checked proofs are used to rule out whole
  classes of errors before production.
* **Cryptography.** Cryptographic code and protocols are verified so
  that their security rests on proved properties rather than on
  testing alone. A proved implementation cannot have the kind of subtle
  bug that tests would only find by luck.
* **AI theorem proving.** Modern AI systems for mathematics, such as
  DeepMind's AlphaProof, work with Lean: they propose proof steps and
  Lean checks them. Because every step is verified, the AI can explore
  freely without ever producing an unchecked argument.
* **Teaching.** Lean is used in university courses and in interactive
  textbooks such as Mathematics in Lean. Students get immediate
  feedback: a proof is either complete and correct, or Lean points at
  the exact step that fails. That turns learning proofs from a matter
  of waiting for a human to mark homework into an interactive exercise.
