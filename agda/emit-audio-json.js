// Thin I/O bridge: writes the exact JSON acoustic specification string evaluated by
// Agda 2.8 (`AudioSynth.allAudioProfilesJson`, compiled via `agda --js --js-cjs`)
// directly to `../docs/audio-profiles.json`. Contains zero synthesis or math logic.

const fs = require("fs");
const path = require("path");
const Module = require("module");

const buildDir = path.join(__dirname, "_build");
process.env.NODE_PATH = buildDir;
Module._initPaths();

const audioSynth = require(path.join(buildDir, "jAgda.AudioSynth.js"));
const jsonContent = audioSynth.allAudioProfilesJson;

const parsed = JSON.parse(jsonContent);
if (!parsed.exhibits || parsed.exhibits.length !== 41) {
  throw new Error(`Expected 41 audio profiles (#00–#40) from Agda, got ${parsed.exhibits ? parsed.exhibits.length : 0}`);
}

const outDir = path.resolve(__dirname, "..", "docs");
fs.mkdirSync(outDir, { recursive: true });
const dest = path.join(outDir, "audio-profiles.json");
fs.writeFileSync(dest, jsonContent, "utf8");
console.log(`Emitted ${dest} (${parsed.exhibits.length} spiral acoustic profiles, ${Buffer.byteLength(jsonContent, "utf8")} bytes)`);
