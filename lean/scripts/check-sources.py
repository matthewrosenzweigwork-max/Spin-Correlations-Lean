#!/usr/bin/env python3
"""Quick checks of the text of the sources, without a build. Exit status 0 if everything passes.
They do not replace the build, check-axioms.py and `lake comparator`, which check the proofs.

1. Every Lean file is a module of at most 10,000 lines. Outside the Challenges there is no `sorry`,
   axiom, `native_decide`, metaprogram or option that weakens the kernel. In the Challenges, in
   Definitions.lean and in Frozen only the commands occur that this script understands (what follows
   the proof of a small theorem or instance in Definitions.lean is not looked at; a change there is in the
   library only, and `lake comparator` compares the results).
2. Every Challenge has at most 1,000 lines and 100 KiB and imports only Mathlib. Like lakefile.toml it
   sets the option `backward.proofsInPublic`, before the first declaration. Every declaration in it
   has a docstring. It repeats definitions and statements of the library word for word, in the same
   order for the definitions, and its unproved theorems are exactly the names in comparator.json.
3. Every Solution consists of imports only, and imports the modules that contain the theorems.
4. Every definition in Definitions.lean and every theorem in SpinCorrelations/Frozen occurs in a
   Challenge. These names are read from the text of the library, not from a list.
5. The 126 definitions and 155 statements in the Challenges have the hashes in scripts/approved.json.
   These hashes were made from the text that the author approved, not from the files of this repository.
6. scripts/theorems.json agrees with the files, and the files of paper/ have the recorded hashes.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
LIB = "SpinCorrelations"
COUNTS = (126, 155)
TOKEN = re.compile(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
FORBIDDEN = re.compile(r"(?<![\w.])(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|opaque|"
                       r"skipKernelTC|bv_decide|reduceBool|ofReduceBool|run_cmd|run_tac|macro|macro_rules|elab|elab_rules|"
                       r"initialize|notation|syntax|meta|run_meta|run_elab|simproc|simproc_decl|builtin_simproc|declare_syntax_cat|"
                       r"infix|infixl|infixr|prefix|postfix|unseal|deriving\s+instance|#eval|#exit)(?![\w'])|"
                       # these also after a dot, as in `Lean.ofReduceBool`
                       r"(?<!\w)(?:sorryAx|skipKernelTC|(?:of)?[rR]educe(?:Bool|Nat)|trustCompiler|by_elab|dsimproc\w*)(?![\w'])|"
                       r"\+native\b|\bnative\s*:=")
OPTIONS = re.compile(r"\bset_option\s+(\S+)")
MODIFIER = r"(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|local|scoped) )*"
KINDS = "theorem|lemma|def|abbrev|structure|instance"
START = re.compile(rf"^(?=(?:{MODIFIER}(?:{KINDS})|namespace|open|variable|section|end)\b)", re.M)
# names are [\w.]+ and not \S+: in `namespace Z@[reducible]instance:LT(ℝ):=…` a command follows without a space
HEADER = re.compile(r"module\s+(?:(?:public )?import (?:all )?[\w.]+\s+)*(?:@\[expose\] )?(?:public )?section|module(?:\s+(?:public )?import (?:all )?[\w.]+)*")
OPTION = "set_option backward.proofsInPublic true"
PLAIN = re.compile(r"namespace [\w.]+|end(?: [\w.]+)?|open (?:scoped )?[\w.]+(?: [\w.]+)*")
# the proof of a theorem in Frozen is one term of Provider; so no command can follow it
PROOF = re.compile(r":=\s+by exact SpinCorrelations\.Provider\.[\w.']+(?: [\w.']+)*\s*")
# a definition and a theorem that one Challenge takes from Lib; they are not among the approved statements
FROM_LIB = {
    "SpinCorrelations.wordAt": "7a3fab8186fca6724064398f7b538f97ae413e9e2f132187a0ff559dffe24377",
    "SpinCorrelations.wordVAt_eq": "7da46e2ccb0b9209c454b5602800d319d23c79fc39ceef0b864ee59fdedd3ae3",
}
errors = []


def commands(name, text):
    """every command of a Challenge, Definitions.lean or a file of Frozen is one that declarations() understands"""
    first, *rest = START.split(strip(text))
    if str(name).endswith("Challenge.lean"):  # the option of lakefile.toml, for a compilation without that file
        first, found, end = first.rstrip().rpartition("\n" + OPTION)
        if not found or end:
            fail(f"{name}: no line `{OPTION}` before the first declaration")
    if not HEADER.fullmatch(first.strip()):
        fail(f"{name}: unexpected text before the first declaration: {' '.join(first.split())[-80:]}")
    space, before = None, ""  # the open namespace; namespaces are not nested, and there is no `section` inside a file
    for i, chunk in enumerate(rest):
        line = " ".join(chunk.split())
        if re.match(r"section\b", line):
            fail(f"{name}: unexpected section")
        elif line.startswith("namespace "):
            if space:
                fail(f"{name}: nested namespace: {line[:80]}")
            space = line.split()[1]
        elif re.match(r"end\b", line):
            if line != (f"end {space}" if space else "end") or (not space and i != len(rest) - 1):
                fail(f"{name}: unexpected end: {line[:80]}")
            if re.match(r"(open|variable)\b", before):  # it would be in the hash of no declaration
                fail(f"{name}: no declaration after: {before[:80]}")
            space = None
        elif not space:
            fail(f"{name}: command outside a namespace: {line[:80]}")
        if re.match(r"(namespace|end|section|open)\b", line) and not PLAIN.fullmatch(line) and not re.fullmatch(r"open [^\n]* in\s*", chunk):
            fail(f"{name}: unexpected command near: {line[:80]}")
        if re.match(r"variable\b", line) and not re.fullmatch(r"variable(?: ?[({\[][^\n]*[)}\]])+(?: in)?\s*", chunk):
            fail(f"{name}: unexpected variable command: {line[:80]}")
        if re.match(r"(open|set_option|variable)\b.* in$", before) and re.match(r"(open|variable)\b", line):
            fail(f"{name}: `in` before another command: {line[:80]}")  # Lean ends the scope of the first line there
        if re.search(r"by exact SpinCorrelations\.Provider\.[^\n]*\n\s*\S", chunk):
            fail(f"{name}: text after a proof")
        before = line
    if space or before != "end":
        fail(f"{name}: the file does not close its namespace and section")


def strip(text):
    """the text without comments; strings are kept"""
    return TOKEN.sub(lambda m: m.group() if m.group()[0] == '"' else " ", text)


def fail(message):
    errors.append(message)


def declarations(text):
    """ordered list of (full name, kind, context, text), without comments"""
    out, spaces, prefix = [], [], ""  # prefix: attributes on their own line, and `open ... in`
    for chunk in START.split(strip(text))[1:]:
        if re.fullmatch(r"(?:@\[[^\]]*\]|(?:open|set_option|variable) [^\n]* in)\s*", chunk):
            prefix += chunk
            continue
        words = chunk.split()
        if words[0] == "namespace":
            spaces.append((words[1], []))
        elif words[0] == "end":
            if spaces and words[1:] == [spaces[-1][0]]:
                spaces.pop()
        elif words[0] in ("open", "variable"):
            (spaces[-1][1] if spaces else []).append(" ".join(words))
        elif words[0] != "section":
            head = re.match(rf"{MODIFIER}({KINDS}) (?:\(priority := \w+\) )?([^\s:({{\[]+)", chunk)
            if head is None:
                head = re.match(rf"{MODIFIER}({KINDS})()", chunk)  # an instance without a name
            kind, name = head.group(1), head.group(2) or "instance: " + statement(" ".join(words))
            context = tuple(line for _, lines in spaces for line in lines)
            out.append((".".join([n for n, _ in spaces] + [name]), kind, context, " ".join(prefix.split() + words)))
            prefix = ""
    return out


def fingerprint(context, body):
    """hash of a declaration without comments, with the `open` and `variable` lines that it is under"""
    return hashlib.sha256("\n".join([*sorted(set(context)), body]).encode()).hexdigest()


def statement(text):
    """a theorem or instance without its proof"""
    depth = 0
    for i, c in enumerate(text):
        depth += c in "([{⟨"
        depth -= c in ")]}⟩"
        if depth == 0 and text.startswith(":=", i):
            return text[:i].rstrip()
    return text


def main():
    files = sorted(p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts)
    library, order = {}, []
    for path in files:
        name, text = path.relative_to(LEAN), path.read_text(encoding="utf-8")
        code = strip(text)
        challenge = re.fullmatch(rf"{LIB}Comparator/\w+/Challenge\.lean", name.as_posix())
        if b"\r" in path.read_bytes() or "«" in code:  # Lean ends a comment at \n only; `«a--b»` is a name
            fail(f"{name}: carriage return or «")
        if "/-" in code or "-/" in code:
            fail(f"{name}: comments cannot be parsed")
        # block comments nest in Lean; `strip` reads them without nesting, so nested ones are not allowed
        if any(m.group() == "/--/" or (m.group().startswith("/-") and "/-" in m.group()[2:]) for m in TOKEN.finditer(text)):
            fail(f"{name}: a comment inside a comment")
        if path.is_symlink() or not code.lstrip().startswith("module\n"):
            fail(f"{name}: not a module")
        if text.count("\n") > 10000:
            fail(f"{name}: more than 10,000 lines")
        for match in FORBIDDEN.finditer(code):
            if not (challenge and match.group() == "sorry"):
                fail(f"{name}: `{match.group()}`")
        for option in OPTIONS.findall(code):
            if option not in ("maxHeartbeats", "synthInstance.maxHeartbeats", "maxRecDepth") and not option.startswith("linter.") and not (
                    challenge and option == "backward.proofsInPublic"):  # its place and value: commands()
                fail(f"{name}: option {option}")
        if name.parts[0] == LIB:
            if name.as_posix() == f"{LIB}/Definitions.lean" or name.parts[1:2] == ("Frozen",):
                commands(name, text)
            for full, kind, context, body in declarations(text):
                if full in library:
                    fail(f"{full} is declared twice")
                library[full] = (kind, context, body, name.as_posix())
                if name.parts[1:2] == ("Frozen",) and not PROOF.fullmatch(body.removeprefix(statement(body)).lstrip()):
                    fail(f"{name}: the proof of {full} is not one term of Provider")
                if name.as_posix() == f"{LIB}/Definitions.lean":
                    order.append(full)

    definitions = [n for n in order if library[n][0] not in ("theorem", "lemma")]
    frozen = {n for n, (kind, _, _, file) in library.items()
              if kind in ("theorem", "lemma") and file.startswith(f"{LIB}/Frozen/")}
    inner = {n for n in order if n not in definitions}  # theorems that occur inside definitions
    if (len(definitions), len(frozen | inner)) != COUNTS:
        fail(f"{len(definitions)} definitions and {len(frozen | inner)} theorems")
    listed, seen = json.loads((LEAN / "scripts/theorems.json").read_text(encoding="utf-8")), set()
    approved = json.loads((LEAN / "scripts/approved.json").read_text(encoding="utf-8"))
    stated = {n for n, (*_, file) in library.items() if file.startswith((f"{LIB}/Frozen/", f"{LIB}/Definitions.lean"))}
    if set(approved) != frozen | set(order) or set(approved) != stated:
        fail("approved.json does not list every definition and theorem once")
    for folder in sorted((LEAN / f"{LIB}Comparator").iterdir()):
        text = (folder / "Challenge.lean").read_text(encoding="utf-8")
        commands(f"{folder.name}/Challenge.lean", text)
        if text.count("\n") > 1000 or len(text.encode()) > 102400:
            fail(f"{folder.name}: Challenge too large")
        for module in re.findall(r"\bimport (?:all )?(\S+)", strip(text)):
            if module.split(".")[0] != "Mathlib":
                fail(f"{folder.name}: Challenge imports {module}")
        found = declarations(text)
        if len(re.findall(rf"/--(?:(?!-/).)*-/\s*{MODIFIER}(?:{KINDS})\b", text, re.S)) != len(found):
            fail(f"{folder.name}: a declaration without a docstring")
        holes = []
        for name, kind, context, body in found:
            if name not in library:
                fail(f"{folder.name}: {name} is not in the library")
                continue
            _, context_lib, body_lib, file_lib = library[name]
            if body.endswith(":= by sorry") and kind in ("theorem", "lemma", "instance"):
                holes.append(name)
                body = body.removesuffix(":= by sorry").rstrip()
                body_lib = body if body_lib.startswith(body + " :=") else body_lib
            if fingerprint(context, body) != {**FROM_LIB, **approved}.get(name):
                fail(f"{folder.name}: {name} is not the approved text")
            # the `open` lines of the two declarations taken from Lib differ; the comparator compares the terms
            if body != body_lib or (set(context) != set(context_lib) and not file_lib.startswith(f"{LIB}/Lib/")):
                fail(f"{folder.name}: {name} differs from the library")
        if len(re.findall(r"\bsorry\b", strip(text))) != len(holes):
            fail(f"{folder.name}: `sorry` outside a theorem")
        if [n for n, *_ in found if n in order] != sorted((n for n, *_ in found if n in order), key=order.index):
            extra = [n for n, *_ in found if n in order]
            fail(f"{folder.name}: definitions in another order, near {next(a for a, b in zip(extra, sorted(extra, key=order.index)) if a != b)}")
        config = {"challenge_module": f"{LIB}Comparator.{folder.name}.Challenge",
                  "solution_module": f"{LIB}Comparator.{folder.name}.Solution", "theorem_names": holes,
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
        if json.loads((folder / "comparator.json").read_text(encoding="utf-8")) != config:
            fail(f"{folder.name}: comparator.json does not list the theorems of the Challenge")
        solution = strip((folder / "Solution.lean").read_text(encoding="utf-8")).split()
        imports = [w for w in solution if w.startswith(LIB)]
        if not all(re.fullmatch(r"[\w.]+", m) for m in imports) or solution != ["module"] + [w for m in imports for w in ("public", "import", m)]:
            fail(f"{folder.name}: Solution contains more than imports")
        for name in holes:
            if name in library and library[name][3].removesuffix(".lean").replace("/", ".") not in imports:
                fail(f"{folder.name}: Solution does not import {name}")
        rows = {r["name"] for r in listed if r["challenge"] == folder.name}
        if not rows <= set(holes):
            fail(f"{folder.name}: theorems.json lists {sorted(rows - set(holes))}")
        seen |= {n for n, *_ in found}
        print(f"{folder.name}: {len(holes)} theorems, {len(found) - len(holes)} definitions")
    for name in sorted((frozen | set(order)) - seen):
        fail(f"{name} is in no Challenge")
    if sorted(r["name"] for r in listed) != sorted(frozen | inner):
        fail("theorems.json does not list every theorem once")
    for row in listed:
        if row["name"] in library and library[row["name"]][3] != row["file"]:
            fail(f"theorems.json: {row['name']} is not in {row['file']}")

    for line in (ROOT / "paper/SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((ROOT / "paper" / name).read_bytes()).hexdigest() != digest:
            fail(f"paper/{name}: wrong hash")
    for message in errors:
        print("FAIL", message)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} Lean files, {len(definitions)} definitions, "
          f"{len(frozen | inner)} theorems)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
