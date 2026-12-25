// Thin I/O bridge: writes the exact (filename, svgMarkup) pairs evaluated by
// Agda 2.8 (`Render.GenerateAll.allSvgFiles`, compiled via `agda --js --js-cjs`)
// directly to `../assets/spirals/*.svg`. Contains zero math or SVG layout logic.

const fs = require("fs");
const path = require("path");
const Module = require("module");

const buildDir = path.join(__dirname, "_build");
process.env.NODE_PATH = buildDir;
Module._initPaths();

const prelude = require(path.join(buildDir, "jAgda.Core.Prelude.js"));
const generator = require(path.join(buildDir, "jAgda.Render.GenerateAll.js"));

const outDir = path.resolve(__dirname, "..", "assets", "spirals");
fs.mkdirSync(outDir, { recursive: true });

const files = generator.allSvgFiles;
if (!Array.isArray(files) || files.length < 43) {
  throw new Error(`Expected at least 43 SVG exhibits from Agda, got ${files ? files.length : 0}`);
}

for (const pair of files) {
  const name = prelude["Σ"].fst(pair);
  const content = prelude["Σ"].snd(pair);
  if (!content.startsWith("<svg ") || !content.trimEnd().endsWith("</svg>")) {
    throw new Error(`Invalid SVG envelope generated for ${name}`);
  }
  const dest = path.join(outDir, name);
  fs.writeFileSync(dest, content, "utf8");
  console.log(`Emitted ${name} (${Buffer.byteLength(content, "utf8")} bytes)`);
}
