import os


from sailtest import *

_SUITE_DIR = os.path.join(TEST_DIR, "symex")


@suite("symex", _SUITE_DIR)
class SymexTests(SailTest):
    """Symbolic execution, using z3."""

    def run(self):
        self.banner("Testing symbolic execution")
        self.run_tests("symex", Batcher(_SUITE_DIR), self._test, testdir=_SUITE_DIR)

    def _test(self, filename, basename):
        # The example values for each path depend on the version of z3
        step(
            f"timeout 60s '{self.sail}' --no-warn -is {basename}.isail {filename}"
            f" | grep -v '^  e.g.' > {basename}.result"
        )
        step(f"diff {basename}.result {basename}.expect")
        if not args.keep_intermediate:
            step(f"rm {basename}.result")
